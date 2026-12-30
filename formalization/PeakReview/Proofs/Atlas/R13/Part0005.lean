module

public import PeakReview.Proofs.Atlas.R13.Tests0000
public import PeakReview.Proofs.Atlas.R13.Tests0001
public import PeakReview.Proofs.Atlas.R13.Tests0002
public import PeakReview.Proofs.Atlas.R13.Tests0003
public import PeakReview.Proofs.Atlas.R13.Tests0004
public import PeakReview.Proofs.Atlas.R13.Tests0005

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R13

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llllllllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) 4 3552) 28 93279) :=
  EmptyBox.join 20 4914 case00llllllllrlll case00llllllllrllr

theorem case00llllllllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) 4 3552) :=
  EmptyBox.join 28 93279 case00llllllllrll case00llllllllrlr

theorem case00llllllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) :=
  EmptyBox.join 4 3552 case00llllllllrl case00llllllllrr

theorem case00llllllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) :=
  EmptyBox.join 5 6393 case00lllllllll case00llllllllr

theorem case00lllllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) :=
  EmptyBox.join 4 4883 case00llllllll case00lllllllr

theorem case00llllllrllrllrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 6891) 3 25565) :=
  EmptyBox.join 4 2101 case00llllllrllrllrlllrl case00llllllrllrllrlllrr

theorem case00llllllrllrllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 6891) :=
  EmptyBox.join 3 25565 case00llllllrllrllrllll case00llllllrllrllrlllr

theorem case00llllllrllrllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) :=
  EmptyBox.join 20 6891 case00llllllrllrllrlll case00llllllrllrllrllr

theorem case00llllllrllrllrlrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 2909) 3 28658) :=
  EmptyBox.join 4 2101 case00llllllrllrllrlrrrl case00llllllrllrllrlrrrr

theorem case00llllllrllrllrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 2909) :=
  EmptyBox.join 3 28658 case00llllllrllrllrlrrl case00llllllrllrllrlrrr

theorem case00llllllrllrllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) :=
  EmptyBox.join 20 2909 case00llllllrllrllrlrl case00llllllrllrllrlrr

theorem case00llllllrllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) :=
  EmptyBox.join 5 15653 case00llllllrllrllrll case00llllllrllrllrlr

theorem case00llllllrllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) :=
  EmptyBox.join 2 23389 case00llllllrllrllrl case00llllllrllrllrr

theorem case00llllllrllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) :=
  EmptyBox.join 3 22982 case00llllllrllrlll case00llllllrllrllr

theorem case00llllllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) :=
  EmptyBox.join 28 94818 case00llllllrllrll case00llllllrllrlr

theorem case00llllllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) :=
  EmptyBox.join 29 32795 case00llllllrllrl case00llllllrllrr

theorem case00llllllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) :=
  EmptyBox.join 29 21213 case00llllllrlll case00llllllrllr

theorem case00llllllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) :=
  EmptyBox.join 4 3622 case00llllllrll case00llllllrlr

theorem case00llllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) :=
  EmptyBox.join 20 9177 case00llllllrl case00llllllrr

theorem case00llllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) :=
  EmptyBox.join 5 11023 case00lllllll case00llllllr

theorem case00lllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) :=
  EmptyBox.join 4 8623 case00llllll case00lllllr

theorem case00llllrlllrllllrrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) 29 8595) 20 4891) :=
  EmptyBox.join 4 4685 case00llllrlllrllllrrrrrrl case00llllrlllrllllrrrrrrr

theorem case00llllrlllrllllrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) 29 8595) :=
  EmptyBox.join 20 4891 case00llllrlllrllllrrrrrl case00llllrlllrllllrrrrrr

theorem case00llllrlllrllllrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) :=
  EmptyBox.join 29 8595 case00llllrlllrllllrrrrl case00llllrlllrllllrrrrr

theorem case00llllrlllrllllrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) :=
  EmptyBox.join 5 23635 case00llllrlllrllllrrrl case00llllrlllrllllrrrr

theorem case00llllrlllrllllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) :=
  EmptyBox.join 3 27368 case00llllrlllrllllrrl case00llllrlllrllllrrr

theorem case00llllrlllrllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) :=
  EmptyBox.join 4 3330 case00llllrlllrllllrl case00llllrlllrllllrr

theorem case00llllrlllrllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) :=
  EmptyBox.join 2 19884 case00llllrlllrlllll case00llllrlllrllllr

theorem case00llllrlllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) :=
  EmptyBox.join 28 85297 case00llllrlllrllll case00llllrlllrlllr

theorem case00llllrlllrllrrrrlrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) 3 29352) 4 1076) :=
  EmptyBox.join 5 30340 case00llllrlllrllrrrrlrrrrl case00llllrlllrllrrrrlrrrrr

theorem case00llllrlllrllrrrrlrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) 3 29352) :=
  EmptyBox.join 4 1076 case00llllrlllrllrrrrlrrrl case00llllrlllrllrrrrlrrrr

theorem case00llllrlllrllrrrrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) :=
  EmptyBox.join 3 29352 case00llllrlllrllrrrrlrrl case00llllrlllrllrrrrlrrr

theorem case00llllrlllrllrrrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) :=
  EmptyBox.join 2 20250 case00llllrlllrllrrrrlrl case00llllrlllrllrrrrlrr

theorem case00llllrlllrllrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) :=
  EmptyBox.join 3 25432 case00llllrlllrllrrrrll case00llllrlllrllrrrrlr

theorem case00llllrlllrllrrrrrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 29 16341) 1 28394) :=
  EmptyBox.join 5 30328 case00llllrlllrllrrrrrrlrll case00llllrlllrllrrrrrrlrlr

theorem case00llllrlllrllrrrrrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 29 16341) :=
  EmptyBox.join 1 28394 case00llllrlllrllrrrrrrlrl case00llllrlllrllrrrrrrlrr

theorem case00llllrlllrllrrrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) :=
  EmptyBox.join 29 16341 case00llllrlllrllrrrrrrll case00llllrlllrllrrrrrrlr

theorem case00llllrlllrllrrrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) :=
  EmptyBox.join 5 30340 case00llllrlllrllrrrrrrrl case00llllrlllrllrrrrrrrr

theorem case00llllrlllrllrrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) :=
  EmptyBox.join 2 21589 case00llllrlllrllrrrrrrl case00llllrlllrllrrrrrrr

theorem case00llllrlllrllrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) :=
  EmptyBox.join 3 27442 case00llllrlllrllrrrrrl case00llllrlllrllrrrrrr

theorem case00llllrlllrllrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) :=
  EmptyBox.join 4 3330 case00llllrlllrllrrrrl case00llllrlllrllrrrrr

theorem case00llllrlllrllrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) :=
  EmptyBox.join 20 5378 case00llllrlllrllrrrl case00llllrlllrllrrrr

theorem case00llllrlllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) :=
  EmptyBox.join 29 8918 case00llllrlllrllrrl case00llllrlllrllrrr

theorem case00llllrlllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) :=
  EmptyBox.join 2 18490 case00llllrlllrllrl case00llllrlllrllrr

theorem case00llllrlllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) :=
  EmptyBox.join 5 26988 case00llllrlllrlll case00llllrlllrllr

theorem case00llllrlllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) :=
  EmptyBox.join 27 16198 case00llllrlllrll case00llllrlllrlr

theorem case00llllrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) :=
  EmptyBox.join 2 24292 case00llllrlllrl case00llllrlllrr

theorem case00llllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) :=
  EmptyBox.join 3 22773 case00llllrllll case00llllrlllr

theorem case00llllrllrrllllrlllrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) 5 23635) 2 20417) :=
  EmptyBox.join 4 1349 case00llllrllrrllllrlllrrrrl case00llllrllrrllllrlllrrrrr

theorem case00llllrllrrllllrlllrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) 5 23635) :=
  EmptyBox.join 2 20417 case00llllrllrrllllrlllrrrl case00llllrllrrllllrlllrrrr

theorem case00llllrllrrllllrlllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) :=
  EmptyBox.join 5 23635 case00llllrllrrllllrlllrrl case00llllrllrrllllrlllrrr

theorem case00llllrllrrllllrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) :=
  EmptyBox.join 3 24861 case00llllrllrrllllrlllrl case00llllrllrrllllrlllrr

theorem case00llllrllrrllllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) :=
  EmptyBox.join 2 19091 case00llllrllrrllllrllll case00llllrllrrllllrlllr

theorem case00llllrllrrllllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) :=
  EmptyBox.join 4 2412 case00llllrllrrllllrlll case00llllrllrrllllrllr

theorem case00llllrllrrllllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) :=
  EmptyBox.join 28 70737 case00llllrllrrllllrll case00llllrllrrllllrlr

theorem case00llllrllrrllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) :=
  EmptyBox.join 20 10693 case00llllrllrrllllrl case00llllrllrrllllrr

theorem case00llllrllrrllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) :=
  EmptyBox.join 20 4486 case00llllrllrrlllll case00llllrllrrllllr

theorem case00llllrllrrlllrllrllrrrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) 20 3980) 5 21690) 3 30815) 1 28283) 2 21807) 20 8092) :=
  EmptyBox.join 3 31893 case00llllrllrrlllrllrllrrrrlrll case00llllrllrrlllrllrllrrrrlrlr

theorem case00llllrllrrlllrllrllrrrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) 20 3980) 5 21690) 3 30815) 1 28283) 2 21807) :=
  EmptyBox.join 20 8092 case00llllrllrrlllrllrllrrrrlrl case00llllrllrrlllrllrllrrrrlrr

theorem case00llllrllrrlllrllrllrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) 20 3980) 5 21690) 3 30815) 1 28283) :=
  EmptyBox.join 2 21807 case00llllrllrrlllrllrllrrrrll case00llllrllrrlllrllrllrrrrlr

theorem case00llllrllrrlllrllrllrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) 20 3980) 5 21690) 3 30815) :=
  EmptyBox.join 1 28283 case00llllrllrrlllrllrllrrrrl case00llllrllrrlllrllrllrrrrr

theorem case00llllrllrrlllrllrllrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) 20 3980) 5 21690) :=
  EmptyBox.join 3 30815 case00llllrllrrlllrllrllrrrl case00llllrllrrlllrllrllrrrr

theorem case00llllrllrrlllrllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) 20 3980) :=
  EmptyBox.join 5 21690 case00llllrllrrlllrllrllrrl case00llllrllrrlllrllrllrrr

theorem case00llllrllrrlllrllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) :=
  EmptyBox.join 20 3980 case00llllrllrrlllrllrllrl case00llllrllrrlllrllrllrr

theorem case00llllrllrrlllrllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) :=
  EmptyBox.join 4 1931 case00llllrllrrlllrllrlll case00llllrllrrlllrllrllr

theorem case00llllrllrrlllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) :=
  EmptyBox.join 20 9976 case00llllrllrrlllrllrll case00llllrllrrlllrllrlr

theorem case00llllrllrrlllrllrrrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 5186) 3 30330) 4 889) 2 21990) 20 10188) :=
  EmptyBox.join 5 25580 case00llllrllrrlllrllrrrrrrll case00llllrllrrlllrllrrrrrrlr

theorem case00llllrllrrlllrllrrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 5186) 3 30330) 4 889) 2 21990) :=
  EmptyBox.join 20 10188 case00llllrllrrlllrllrrrrrrl case00llllrllrrlllrllrrrrrrr

theorem case00llllrllrrlllrllrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 5186) 3 30330) 4 889) :=
  EmptyBox.join 2 21990 case00llllrllrrlllrllrrrrrl case00llllrllrrlllrllrrrrrr

theorem case00llllrllrrlllrllrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 5186) 3 30330) :=
  EmptyBox.join 4 889 case00llllrllrrlllrllrrrrl case00llllrllrrlllrllrrrrr

theorem case00llllrllrrlllrllrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 5186) :=
  EmptyBox.join 3 30330 case00llllrllrrlllrllrrrl case00llllrllrrlllrllrrrr

theorem case00llllrllrrlllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) :=
  EmptyBox.join 20 5186 case00llllrllrrlllrllrrl case00llllrllrrlllrllrrr

theorem case00llllrllrrlllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) :=
  EmptyBox.join 5 23635 case00llllrllrrlllrllrl case00llllrllrrlllrllrr

theorem case00llllrllrrlllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) :=
  EmptyBox.join 2 20375 case00llllrllrrlllrlll case00llllrllrrlllrllr

theorem case00llllrllrrlllrlrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) 28 67344) 5 23635) :=
  EmptyBox.join 5 21690 case00llllrllrrlllrlrrlll case00llllrllrrlllrlrrllr

theorem case00llllrllrrlllrlrrlrlrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) 28 67344) 5 23635) 3 31629) 2 20686) 27 9980) 27 13117) :=
  EmptyBox.join 4 1931 case00llllrllrrlllrlrrlrlrrll case00llllrllrrlllrlrrlrlrrlr

theorem case00llllrllrrlllrlrrlrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) 28 67344) 5 23635) 3 31629) 2 20686) 27 9980) :=
  EmptyBox.join 27 13117 case00llllrllrrlllrlrrlrlrrl case00llllrllrrlllrlrrlrlrrr

theorem case00llllrllrrlllrlrrlrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) 28 67344) 5 23635) 3 31629) 2 20686) :=
  EmptyBox.join 27 9980 case00llllrllrrlllrlrrlrlrl case00llllrllrrlllrlrrlrlrr

theorem case00llllrllrrlllrlrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) 28 67344) 5 23635) 3 31629) :=
  EmptyBox.join 2 20686 case00llllrllrrlllrlrrlrll case00llllrllrrlllrlrrlrlr

theorem case00llllrllrrlllrlrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) 28 67344) 5 23635) :=
  EmptyBox.join 3 31629 case00llllrllrrlllrlrrlrl case00llllrllrrlllrlrrlrr

theorem case00llllrllrrlllrlrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) 28 67344) :=
  EmptyBox.join 5 23635 case00llllrllrrlllrlrrll case00llllrllrrlllrlrrlr

theorem case00llllrllrrlllrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 19222) :=
  EmptyBox.join 28 67344 case00llllrllrrlllrlrrl case00llllrllrrlllrlrrr

theorem case00llllrllrrlllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) :=
  EmptyBox.join 2 19222 case00llllrllrrlllrlrl case00llllrllrrlllrlrr

theorem case00llllrllrrlllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) :=
  EmptyBox.join 29 28081 case00llllrllrrlllrll case00llllrllrrlllrlr

theorem case00llllrllrrlllrrlrlrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 3 31002) 29 31146) 20 10315) 2 19387) 19 8767) :=
  EmptyBox.join 2 21047 case00llllrllrrlllrrlrlrllrll case00llllrllrrlllrrlrlrllrlr

theorem case00llllrllrrlllrrlrlrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 3 31002) 29 31146) 20 10315) 2 19387) :=
  EmptyBox.join 19 8767 case00llllrllrrlllrrlrlrllrl case00llllrllrrlllrrlrlrllrr

theorem case00llllrllrrlllrrlrlrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 3 31002) 29 31146) 20 10315) :=
  EmptyBox.join 2 19387 case00llllrllrrlllrrlrlrlll case00llllrllrrlllrrlrlrllr

theorem case00llllrllrrlllrrlrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 3 31002) 29 31146) :=
  EmptyBox.join 20 10315 case00llllrllrrlllrrlrlrll case00llllrllrrlllrrlrlrlr

theorem case00llllrllrrlllrrlrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 3 31002) :=
  EmptyBox.join 29 31146 case00llllrllrrlllrrlrlrl case00llllrllrrlllrrlrlrr

theorem case00llllrllrrlllrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) :=
  EmptyBox.join 3 31002 case00llllrllrrlllrrlrll case00llllrllrrlllrrlrlr

theorem case00llllrllrrlllrrlrrrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 2 20299) 20 11764) 4 4642) 3 30828) 29 31175) :=
  EmptyBox.join 5 25423 case00llllrllrrlllrrlrrrllrll case00llllrllrrlllrrlrrrllrlr

theorem case00llllrllrrlllrrlrrrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 2 20299) 20 11764) 4 4642) 3 30828) :=
  EmptyBox.join 29 31175 case00llllrllrrlllrrlrrrllrl case00llllrllrrlllrrlrrrllrr

theorem case00llllrllrrlllrrlrrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 2 20299) 20 11764) 4 4642) :=
  EmptyBox.join 3 30828 case00llllrllrrlllrrlrrrlll case00llllrllrrlllrrlrrrllr

theorem case00llllrllrrlllrrlrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 2 20299) 20 11764) :=
  EmptyBox.join 4 4642 case00llllrllrrlllrrlrrrll case00llllrllrrlllrrlrrrlr

theorem case00llllrllrrlllrrlrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) 2 20299) :=
  EmptyBox.join 20 11764 case00llllrllrrlllrrlrrrl case00llllrllrrlllrrlrrrr

theorem case00llllrllrrlllrrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) 5 23261) :=
  EmptyBox.join 2 20299 case00llllrllrrlllrrlrrl case00llllrllrrlllrrlrrr

theorem case00llllrllrrlllrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) 20 4352) :=
  EmptyBox.join 5 23261 case00llllrllrrlllrrlrl case00llllrllrrlllrrlrr

theorem case00llllrllrrlllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 28 75142) :=
  EmptyBox.join 20 4352 case00llllrllrrlllrrll case00llllrllrrlllrrlr

theorem case00llllrllrrlllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) :=
  EmptyBox.join 28 75142 case00llllrllrrlllrrl case00llllrllrrlllrrr

theorem case00llllrllrrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) :=
  EmptyBox.join 4 3330 case00llllrllrrlllrl case00llllrllrrlllrr

theorem case00llllrllrrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) :=
  EmptyBox.join 3 28564 case00llllrllrrllll case00llllrllrrlllr

theorem case00llllrllrrllrlllrllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 3 25402) 20 9513) 4 2412) 5 21690) 2 24941) 20 3239) :=
  EmptyBox.join 3 29674 case00llllrllrrllrlllrllrlrl case00llllrllrrllrlllrllrlrr

theorem case00llllrllrrllrlllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 3 25402) 20 9513) 4 2412) 5 21690) 2 24941) :=
  EmptyBox.join 20 3239 case00llllrllrrllrlllrllrll case00llllrllrrllrlllrllrlr

theorem case00llllrllrrllrlllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 3 25402) 20 9513) 4 2412) 5 21690) :=
  EmptyBox.join 2 24941 case00llllrllrrllrlllrllrl case00llllrllrrllrlllrllrr

theorem case00llllrllrrllrlllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 3 25402) 20 9513) 4 2412) :=
  EmptyBox.join 5 21690 case00llllrllrrllrlllrlll case00llllrllrrllrlllrllr

theorem case00llllrllrrllrlllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 3 25402) 20 9513) :=
  EmptyBox.join 4 2412 case00llllrllrrllrlllrll case00llllrllrrllrlllrlr

theorem case00llllrllrrllrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 3 25402) :=
  EmptyBox.join 20 9513 case00llllrllrrllrlllrl case00llllrllrrllrlllrr

theorem case00llllrllrrllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) :=
  EmptyBox.join 3 25402 case00llllrllrrllrllll case00llllrllrrllrlllr

theorem case00llllrllrrllrllrllrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) 20 10190) 3 28564) 2 24941) 20 3682) 29 28480) :=
  EmptyBox.join 5 25580 case00llllrllrrllrllrllrlrll case00llllrllrrllrllrllrlrlr

theorem case00llllrllrrllrllrllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) 20 10190) 3 28564) 2 24941) 20 3682) :=
  EmptyBox.join 29 28480 case00llllrllrrllrllrllrlrl case00llllrllrrllrllrllrlrr

theorem case00llllrllrrllrllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) 20 10190) 3 28564) 2 24941) :=
  EmptyBox.join 20 3682 case00llllrllrrllrllrllrll case00llllrllrrllrllrllrlr

theorem case00llllrllrrllrllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) 20 10190) 3 28564) :=
  EmptyBox.join 2 24941 case00llllrllrrllrllrllrl case00llllrllrrllrllrllrr

theorem case00llllrllrrllrllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) 20 10190) :=
  EmptyBox.join 3 28564 case00llllrllrrllrllrlll case00llllrllrrllrllrllr

theorem case00llllrllrrllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) :=
  EmptyBox.join 20 10190 case00llllrllrrllrllrll case00llllrllrrllrllrlr

theorem case00llllrllrrllrllrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) 20 10490) 3 26900) :=
  EmptyBox.join 29 28081 case00llllrllrrllrllrrlrl case00llllrllrrllrllrrlrr

theorem case00llllrllrrllrllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) 20 10490) :=
  EmptyBox.join 3 26900 case00llllrllrrllrllrrll case00llllrllrrllrllrrlr

theorem case00llllrllrrllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) 4 2412) :=
  EmptyBox.join 20 10490 case00llllrllrrllrllrrl case00llllrllrrllrllrrr

theorem case00llllrllrrllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) 5 23635) :=
  EmptyBox.join 4 2412 case00llllrllrrllrllrl case00llllrllrrllrllrr

theorem case00llllrllrrllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) 2 27256) :=
  EmptyBox.join 5 23635 case00llllrllrrllrlll case00llllrllrrllrllr

theorem case00llllrllrrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 28 73717) :=
  EmptyBox.join 2 27256 case00llllrllrrllrll case00llllrllrrllrlr

theorem case00llllrllrrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) :=
  EmptyBox.join 28 73717 case00llllrllrrllrl case00llllrllrrllrr

theorem case00llllrllrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) :=
  EmptyBox.join 2 23265 case00llllrllrrlll case00llllrllrrllr

theorem case00llllrllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) :=
  EmptyBox.join 29 34206 case00llllrllrrll case00llllrllrrlr

theorem case00llllrllrrrlllrllrlrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 20 11925) 3 25046) 5 30340) 2 20873) 4 1249) 3 26191) :=
  EmptyBox.join 29 28306 case00llllrllrrrlllrllrlrrrl case00llllrllrrrlllrllrlrrrr

theorem case00llllrllrrrlllrllrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 20 11925) 3 25046) 5 30340) 2 20873) 4 1249) :=
  EmptyBox.join 3 26191 case00llllrllrrrlllrllrlrrl case00llllrllrrrlllrllrlrrr

theorem case00llllrllrrrlllrllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 20 11925) 3 25046) 5 30340) 2 20873) :=
  EmptyBox.join 4 1249 case00llllrllrrrlllrllrlrl case00llllrllrrrlllrllrlrr

theorem case00llllrllrrrlllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 20 11925) 3 25046) 5 30340) :=
  EmptyBox.join 2 20873 case00llllrllrrrlllrllrll case00llllrllrrrlllrllrlr

theorem case00llllrllrrrlllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 20 11925) 3 25046) :=
  EmptyBox.join 5 30340 case00llllrllrrrlllrllrl case00llllrllrrrlllrllrr

theorem case00llllrllrrrlllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 20 11925) :=
  EmptyBox.join 3 25046 case00llllrllrrrlllrlll case00llllrllrrrlllrllr

theorem case00llllrllrrrlllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) :=
  EmptyBox.join 20 11925 case00llllrllrrrlllrll case00llllrllrrrlllrlr

theorem case00llllrllrrrlllrrlrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 29 28081) 2 20754) 5 30340) 20 12026) :=
  EmptyBox.join 3 30330 case00llllrllrrrlllrrlrlll case00llllrllrrrlllrrlrllr

theorem case00llllrllrrrlllrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 29 28081) 2 20754) 5 30340) :=
  EmptyBox.join 20 12026 case00llllrllrrrlllrrlrll case00llllrllrrrlllrrlrlr

theorem case00llllrllrrrlllrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 29 28081) 2 20754) :=
  EmptyBox.join 5 30340 case00llllrllrrrlllrrlrl case00llllrllrrrlllrrlrr

theorem case00llllrllrrrlllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) 29 28081) :=
  EmptyBox.join 2 20754 case00llllrllrrrlllrrll case00llllrllrrrlllrrlr

theorem case00llllrllrrrlllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) 3 28564) :=
  EmptyBox.join 29 28081 case00llllrllrrrlllrrl case00llllrllrrrlllrrr

theorem case00llllrllrrrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 20 5777) :=
  EmptyBox.join 3 28564 case00llllrllrrrlllrl case00llllrllrrrlllrr

theorem case00llllrllrrrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) :=
  EmptyBox.join 20 5777 case00llllrllrrrllll case00llllrllrrrlllr

theorem case00llllrllrrrllrllrlrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28564) 5 30340) 11 8740) 3 30330) 20 10439) :=
  EmptyBox.join 5 28932 case00llllrllrrrllrllrlrlll case00llllrllrrrllrllrlrllr

theorem case00llllrllrrrllrllrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28564) 5 30340) 11 8740) 3 30330) :=
  EmptyBox.join 20 10439 case00llllrllrrrllrllrlrll case00llllrllrrrllrllrlrlr

theorem case00llllrllrrrllrllrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28564) 5 30340) 11 8740) 3 30330) :=
  EmptyBox.join 20 10211 case00llllrllrrrllrllrlrrl case00llllrllrrrllrllrlrrr

theorem case00llllrllrrrllrllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28564) 5 30340) 11 8740) :=
  EmptyBox.join 3 30330 case00llllrllrrrllrllrlrl case00llllrllrrrllrllrlrr

theorem case00llllrllrrrllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28564) 5 30340) :=
  EmptyBox.join 11 8740 case00llllrllrrrllrllrll case00llllrllrrrllrllrlr

theorem case00llllrllrrrllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28564) 5 30340) :=
  EmptyBox.join 2 25049 case00llllrllrrrllrllrrl case00llllrllrrrllrllrrr

theorem case00llllrllrrrllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28564) :=
  EmptyBox.join 5 30340 case00llllrllrrrllrllrl case00llllrllrrrllrllrr

theorem case00llllrllrrrllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) :=
  EmptyBox.join 3 28564 case00llllrllrrrllrlll case00llllrllrrrllrllr

theorem case00llllrllrrrllrlrlrlrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 3 25000) 5 30340) 20 4912) 20 10736) 2 25049) 28 53497) 19 5541) :=
  EmptyBox.join 4 1034 case00llllrllrrrllrlrlrlrlllrl case00llllrllrrrllrlrlrlrlllrr

theorem case00llllrllrrrllrlrlrlrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 3 25000) 5 30340) 20 4912) 20 10736) 2 25049) 28 53497) :=
  EmptyBox.join 19 5541 case00llllrllrrrllrlrlrlrllll case00llllrllrrrllrlrlrlrlllr

theorem case00llllrllrrrllrlrlrlrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 3 25000) 5 30340) 20 4912) 20 10736) 2 25049) :=
  EmptyBox.join 28 53497 case00llllrllrrrllrlrlrlrlll case00llllrllrrrllrlrlrlrllr

theorem case00llllrllrrrllrlrlrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 3 25000) 5 30340) 20 4912) 20 10736) :=
  EmptyBox.join 2 25049 case00llllrllrrrllrlrlrlrll case00llllrllrrrllrlrlrlrlr

theorem case00llllrllrrrllrlrlrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 3 25000) 5 30340) 20 4912) :=
  EmptyBox.join 20 10736 case00llllrllrrrllrlrlrlrl case00llllrllrrrllrlrlrlrr

theorem case00llllrllrrrllrlrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 3 25000) 5 30340) :=
  EmptyBox.join 20 4912 case00llllrllrrrllrlrlrll case00llllrllrrrllrlrlrlr

theorem case00llllrllrrrllrlrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 3 25000) :=
  EmptyBox.join 5 30340 case00llllrllrrrllrlrlrl case00llllrllrrrllrlrlrr

theorem case00llllrllrrrllrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) :=
  EmptyBox.join 3 25000 case00llllrllrrrllrlrll case00llllrllrrrllrlrlr

theorem case00llllrllrrrllrlrrllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 28 55830) 5 30340) 20 10846) 2 25678) 28 20471) :=
  EmptyBox.join 5 28932 case00llllrllrrrllrlrrllllrl case00llllrllrrrllrlrrllllrr

theorem case00llllrllrrrllrlrrllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 28 55830) 5 30340) 20 10846) 2 25678) :=
  EmptyBox.join 28 20471 case00llllrllrrrllrlrrlllll case00llllrllrrrllrlrrllllr

theorem case00llllrllrrrllrlrrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 28 55830) 5 30340) 20 10846) :=
  EmptyBox.join 2 25678 case00llllrllrrrllrlrrllll case00llllrllrrrllrlrrlllr

theorem case00llllrllrrrllrlrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 28 55830) 5 30340) :=
  EmptyBox.join 20 10846 case00llllrllrrrllrlrrlll case00llllrllrrrllrlrrllr

theorem case00llllrllrrrllrlrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) 28 55830) :=
  EmptyBox.join 5 30340 case00llllrllrrrllrlrrll case00llllrllrrrllrlrrlr

theorem case00llllrllrrrllrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) 3 28217) :=
  EmptyBox.join 28 55830 case00llllrllrrrllrlrrl case00llllrllrrrllrlrrr

theorem case00llllrllrrrllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) 29 28259) :=
  EmptyBox.join 3 28217 case00llllrllrrrllrlrl case00llllrllrrrllrlrr

theorem case00llllrllrrrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) 2 27332) :=
  EmptyBox.join 29 28259 case00llllrllrrrllrll case00llllrllrrrllrlr

theorem case00llllrllrrrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 2 23395) :=
  EmptyBox.join 2 27332 case00llllrllrrrllrl case00llllrllrrrllrr

theorem case00llllrllrrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) :=
  EmptyBox.join 2 23395 case00llllrllrrrlll case00llllrllrrrllr

theorem case00llllrllrrrlrrlrllrrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 28 61227) 19 5438) 2 19548) 4 3866) 20 12133) 5 30340) :=
  EmptyBox.join 29 28081 case00llllrllrrrlrrlrllrrllll case00llllrllrrrlrrlrllrrlllr

theorem case00llllrllrrrlrrlrllrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 28 61227) 19 5438) 2 19548) 4 3866) 20 12133) :=
  EmptyBox.join 5 30340 case00llllrllrrrlrrlrllrrlll case00llllrllrrrlrrlrllrrllr

theorem case00llllrllrrrlrrlrllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 28 61227) 19 5438) 2 19548) 4 3866) :=
  EmptyBox.join 20 12133 case00llllrllrrrlrrlrllrrll case00llllrllrrrlrrlrllrrlr

theorem case00llllrllrrrlrrlrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 28 61227) 19 5438) 2 19548) :=
  EmptyBox.join 4 3866 case00llllrllrrrlrrlrllrrl case00llllrllrrrlrrlrllrrr

theorem case00llllrllrrrlrrlrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 28 61227) 19 5438) :=
  EmptyBox.join 2 19548 case00llllrllrrrlrrlrllrl case00llllrllrrrlrrlrllrr

theorem case00llllrllrrrlrrlrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 28 61227) :=
  EmptyBox.join 19 5438 case00llllrllrrrlrrlrlll case00llllrllrrrlrrlrllr

theorem case00llllrllrrrlrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) :=
  EmptyBox.join 28 61227 case00llllrllrrrlrrlrll case00llllrllrrrlrrlrlr

theorem case00llllrllrrrlrrlrrrrllllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) 27 9500) 27 13862) 5 30340) 28 62916) 4 4343) 2 21671) 20 12059) :=
  EmptyBox.join 5 28932 case00llllrllrrrlrrlrrrrllllrll case00llllrllrrrlrrlrrrrllllrlr

theorem case00llllrllrrrlrrlrrrrllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) 27 9500) 27 13862) 5 30340) 28 62916) 4 4343) 2 21671) :=
  EmptyBox.join 20 12059 case00llllrllrrrlrrlrrrrllllrl case00llllrllrrrlrrlrrrrllllrr

theorem case00llllrllrrrlrrlrrrrllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) 27 9500) 27 13862) 5 30340) 28 62916) 4 4343) :=
  EmptyBox.join 2 21671 case00llllrllrrrlrrlrrrrlllll case00llllrllrrrlrrlrrrrllllr

theorem case00llllrllrrrlrrlrrrrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) 27 9500) 27 13862) 5 30340) 28 62916) :=
  EmptyBox.join 4 4343 case00llllrllrrrlrrlrrrrllll case00llllrllrrrlrrlrrrrlllr

theorem case00llllrllrrrlrrlrrrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) 27 9500) 27 13862) 5 30340) :=
  EmptyBox.join 28 62916 case00llllrllrrrlrrlrrrrlll case00llllrllrrrlrrlrrrrllr

theorem case00llllrllrrrlrrlrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) 27 9500) 27 13862) :=
  EmptyBox.join 5 30340 case00llllrllrrrlrrlrrrrll case00llllrllrrrlrrlrrrrlr

theorem case00llllrllrrrlrrlrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) 27 9500) :=
  EmptyBox.join 27 13862 case00llllrllrrrlrrlrrrrl case00llllrllrrrlrrlrrrrr

theorem case00llllrllrrrlrrlrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) 2 19470) :=
  EmptyBox.join 27 9500 case00llllrllrrrlrrlrrrl case00llllrllrrrlrrlrrrr

theorem case00llllrllrrrlrrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) 3 29773) :=
  EmptyBox.join 2 19470 case00llllrllrrrlrrlrrl case00llllrllrrrlrrlrrr

theorem case00llllrllrrrlrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 20 5681) :=
  EmptyBox.join 3 29773 case00llllrllrrrlrrlrl case00llllrllrrrlrrlrr

theorem case00llllrllrrrlrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) :=
  EmptyBox.join 20 5681 case00llllrllrrrlrrll case00llllrllrrrlrrlr

theorem case00llllrllrrrlrrrlrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 2 30250) 29 28081) 2 26199) 3 29253) 5 30340) :=
  EmptyBox.join 4 3811 case00llllrllrrrlrrrlrlrll case00llllrllrrrlrrrlrlrlr

theorem case00llllrllrrrlrrrlrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 2 30250) 29 28081) 2 26199) 3 29253) :=
  EmptyBox.join 5 30340 case00llllrllrrrlrrrlrlrl case00llllrllrrrlrrrlrlrr

theorem case00llllrllrrrlrrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 2 30250) 29 28081) 2 26199) :=
  EmptyBox.join 3 29253 case00llllrllrrrlrrrlrll case00llllrllrrrlrrrlrlr

theorem case00llllrllrrrlrrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 2 30250) 29 28081) :=
  EmptyBox.join 2 26199 case00llllrllrrrlrrrlrl case00llllrllrrrlrrrlrr

theorem case00llllrllrrrlrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) 2 30250) :=
  EmptyBox.join 29 28081 case00llllrllrrrlrrrll case00llllrllrrrlrrrlr

theorem case00llllrllrrrlrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) 2 23265) :=
  EmptyBox.join 2 30250 case00llllrllrrrlrrrl case00llllrllrrrlrrrr

theorem case00llllrllrrrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) 3 26562) :=
  EmptyBox.join 2 23265 case00llllrllrrrlrrl case00llllrllrrrlrrr

theorem case00llllrllrrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 4 2412) :=
  EmptyBox.join 3 26562 case00llllrllrrrlrl case00llllrllrrrlrr

theorem case00llllrllrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) :=
  EmptyBox.join 4 2412 case00llllrllrrrll case00llllrllrrrlr

theorem case00llllrllrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 21322) :=
  EmptyBox.join 3 28374 case00llllrllrrrrrl case00llllrllrrrrrr

theorem case00llllrllrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) :=
  EmptyBox.join 2 21322 case00llllrllrrrrl case00llllrllrrrrr

theorem case00llllrllrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) :=
  EmptyBox.join 29 34206 case00llllrllrrrl case00llllrllrrrr

theorem case00llllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) :=
  EmptyBox.join 5 26988 case00llllrllrrl case00llllrllrrr

theorem case00llllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) :=
  EmptyBox.join 3 22759 case00llllrllrl case00llllrllrr

theorem case00llllrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) :=
  EmptyBox.join 29 23646 case00llllrlll case00llllrllr

theorem case00llllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) :=
  EmptyBox.join 20 14571 case00llllrll case00llllrlr

theorem case00llllrrrlrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 7568) 20 13897) 5 26988) 2 28063) 28 74438) :=
  EmptyBox.join 1 23265 case00llllrrrlrlll case00llllrrrlrllr

theorem case00llllrrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 7568) 20 13897) 5 26988) 2 28063) :=
  EmptyBox.join 28 74438 case00llllrrrlrll case00llllrrrlrlr

theorem case00llllrrrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 7568) 20 13897) 5 26988) :=
  EmptyBox.join 2 28063 case00llllrrrlrl case00llllrrrlrr

theorem case00llllrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 7568) 20 13897) :=
  EmptyBox.join 5 26988 case00llllrrrll case00llllrrrlr

theorem case00llllrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 7568) :=
  EmptyBox.join 20 13897 case00llllrrrl case00llllrrrr

theorem case00llllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) :=
  EmptyBox.join 20 7568 case00llllrrl case00llllrrr

theorem case00llllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) :=
  EmptyBox.join 4 5742 case00llllrl case00llllrr

theorem case00llll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) :=
  EmptyBox.join 5 19005 case00lllll case00llllr

theorem case00lll : EmptyBox (config 13 0) (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) :=
  EmptyBox.join 4 13672 case00llll case00lllr

theorem case00ll : EmptyBox (config 13 0) (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) :=
  EmptyBox.join 29 48790 case00lll case00llr

theorem case00l : EmptyBox (config 13 0) (setHi (seed (config 13 0)) 4 19865) :=
  EmptyBox.join 20 20326 case00ll case00lr

theorem case00 : EmptyBox (config 13 0) (seed (config 13 0)) :=
  EmptyBox.join 4 19865 case00l case00r

theorem done00 : rejects (config 13 0) := EmptyBox.done case00

theorem case02 : EmptyBox (config 13 2) (seed (config 13 2)) :=
  EmptyBox.join 28 58641 case02l case02r

theorem done02 : rejects (config 13 2) := EmptyBox.done case02

theorem case10 : EmptyBox (config 13 10) (seed (config 13 10)) :=
  EmptyBox.join 4 19005 case10l case10r

theorem done10 : rejects (config 13 10) := EmptyBox.done case10

theorem done16 : rejects (config 13 16) := EmptyBox.done case16

theorem done18 : rejects (config 13 18) := EmptyBox.done case18

theorem case26lll : EmptyBox (config 13 26) (setHi (setHi (setHi (seed (config 13 26)) 4 19005) 5 13763) 4 11023) :=
  EmptyBox.join 3 6881 case26llll case26lllr

theorem case26llrllrr : EmptyBox (config 13 26) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 13 26)) 4 19005) 5 13763) 4 11023) 29 48790) 5 5780) 2 9503) 29 28728) :=
  EmptyBox.join 29 37154 case26llrllrrl case26llrllrrr

theorem case26llrllr : EmptyBox (config 13 26) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 13 26)) 4 19005) 5 13763) 4 11023) 29 48790) 5 5780) 2 9503) :=
  EmptyBox.join 29 28728 case26llrllrl case26llrllrr

theorem case26llrll : EmptyBox (config 13 26) (setHi (setHi (setLo (setHi (setHi (seed (config 13 26)) 4 19005) 5 13763) 4 11023) 29 48790) 5 5780) :=
  EmptyBox.join 2 9503 case26llrlll case26llrllr

theorem case26llrl : EmptyBox (config 13 26) (setHi (setLo (setHi (setHi (seed (config 13 26)) 4 19005) 5 13763) 4 11023) 29 48790) :=
  EmptyBox.join 5 5780 case26llrll case26llrlr

theorem case26llr : EmptyBox (config 13 26) (setLo (setHi (setHi (seed (config 13 26)) 4 19005) 5 13763) 4 11023) :=
  EmptyBox.join 29 48790 case26llrl case26llrr

theorem case26ll : EmptyBox (config 13 26) (setHi (setHi (seed (config 13 26)) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case26lll case26llr

theorem case26l : EmptyBox (config 13 26) (setHi (seed (config 13 26)) 4 19005) :=
  EmptyBox.join 5 13763 case26ll case26lr

theorem case26rl : EmptyBox (config 13 26) (setHi (setLo (seed (config 13 26)) 4 19005) 5 13763) :=
  EmptyBox.join 29 48790 case26rll case26rlr

theorem case26r : EmptyBox (config 13 26) (setLo (seed (config 13 26)) 4 19005) :=
  EmptyBox.join 5 13763 case26rl case26rr

theorem case26 : EmptyBox (config 13 26) (seed (config 13 26)) :=
  EmptyBox.join 4 19005 case26l case26r

theorem done26 : rejects (config 13 26) := EmptyBox.done case26

theorem case32llllllllrllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) 4 1932) 3 22880) :=
  EmptyBox.join 29 28728 case32llllllllrllrl case32llllllllrllrr

theorem case32llllllllrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) 4 1932) :=
  EmptyBox.join 3 22880 case32llllllllrlll case32llllllllrllr

theorem case32llllllllrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) :=
  EmptyBox.join 4 1932 case32llllllllrll case32llllllllrlr

theorem case32llllllllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) :=
  EmptyBox.join 20 4905 case32llllllllrl case32llllllllrr

theorem case32llllllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) :=
  EmptyBox.join 5 6393 case32lllllllll case32llllllllr

theorem case32lllllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) :=
  EmptyBox.join 4 4601 case32llllllll case32lllllllr

theorem case32llllllrllrrlllrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) 29 26790) 3 28421) :=
  EmptyBox.join 5 15653 case32llllllrllrrlllrrl case32llllllrllrrlllrrr

theorem case32llllllrllrrlllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) 29 26790) :=
  EmptyBox.join 3 28421 case32llllllrllrrlllrl case32llllllrllrrlllrr

theorem case32llllllrllrrlll : EmptyBox (config 13 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) :=
  EmptyBox.join 29 26790 case32llllllrllrrllll case32llllllrllrrlllr

theorem case32llllllrllrrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) :=
  EmptyBox.join 2 23487 case32llllllrllrrlll case32llllllrllrrllr

theorem case32llllllrllrrl : EmptyBox (config 13 32) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) :=
  EmptyBox.join 28 83812 case32llllllrllrrll case32llllllrllrrlr

theorem case32llllllrllrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) :=
  EmptyBox.join 29 32937 case32llllllrllrrl case32llllllrllrrr

theorem case32llllllrllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) :=
  EmptyBox.join 3 22418 case32llllllrllrl case32llllllrllrr

theorem case32llllllrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) :=
  EmptyBox.join 29 21458 case32llllllrlll case32llllllrllr

theorem case32llllllrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) :=
  EmptyBox.join 27 16387 case32llllllrll case32llllllrlr

theorem case32llllllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) :=
  EmptyBox.join 4 3287 case32llllllrl case32llllllrr

theorem case32llllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) :=
  EmptyBox.join 5 11023 case32lllllll case32llllllr

theorem case32lllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) :=
  EmptyBox.join 4 7827 case32llllll case32lllllr

theorem case32llll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) :=
  EmptyBox.join 29 48790 case32lllll case32llllr

theorem case32lll : EmptyBox (config 13 32) (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) :=
  EmptyBox.join 20 10664 case32llll case32lllr

theorem case32ll : EmptyBox (config 13 32) (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) :=
  EmptyBox.join 4 11897 case32lll case32llr

theorem case32lrlllrllllrlrlrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 20 4693) 1 7576) :=
  EmptyBox.join 5 24848 case32lrlllrllllrlrlrrl case32lrlllrllllrlrlrrr

theorem case32lrlllrllllrlrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 20 4693) :=
  EmptyBox.join 1 7576 case32lrlllrllllrlrlrl case32lrlllrllllrlrlrr

theorem case32lrlllrllllrlrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) :=
  EmptyBox.join 20 4693 case32lrlllrllllrlrll case32lrlllrllllrlrlr

theorem case32lrlllrllllrlrrlrlrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) 5 22394) 20 9106) :=
  EmptyBox.join 3 30266 case32lrlllrllllrlrrlrlrlll case32lrlllrllllrlrrlrlrllr

theorem case32lrlllrllllrlrrlrlrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) 5 22394) :=
  EmptyBox.join 20 9106 case32lrlllrllllrlrrlrlrll case32lrlllrllllrlrrlrlrlr

theorem case32lrlllrllllrlrrlrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) :=
  EmptyBox.join 5 22394 case32lrlllrllllrlrrlrlrl case32lrlllrllllrlrrlrlrr

theorem case32lrlllrllllrlrrlrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) :=
  EmptyBox.join 2 19044 case32lrlllrllllrlrrlrll case32lrlllrllllrlrrlrlr

theorem case32lrlllrllllrlrrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) :=
  EmptyBox.join 4 2289 case32lrlllrllllrlrrlrl case32lrlllrllllrlrrlrr

theorem case32lrlllrllllrlrrl : EmptyBox (config 13 32) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) :=
  EmptyBox.join 29 26765 case32lrlllrllllrlrrll case32lrlllrllllrlrrlr

theorem case32lrlllrllllrlrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) :=
  EmptyBox.join 5 24848 case32lrlllrllllrlrrl case32lrlllrllllrlrrr

theorem case32lrlllrllllrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) :=
  EmptyBox.join 3 28454 case32lrlllrllllrlrl case32lrlllrllllrlrr

theorem case32lrlllrllllrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) :=
  EmptyBox.join 29 22407 case32lrlllrllllrll case32lrlllrllllrlr

theorem case32lrlllrllllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) :=
  EmptyBox.join 5 29080 case32lrlllrllllrl case32lrlllrllllrr

theorem case32lrlllrllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) :=
  EmptyBox.join 29 9182 case32lrlllrlllll case32lrlllrllllr

theorem case32lrlllrlll : EmptyBox (config 13 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) :=
  EmptyBox.join 2 23411 case32lrlllrllll case32lrlllrlllr

theorem case32lrlllrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) :=
  EmptyBox.join 28 58214 case32lrlllrlll case32lrlllrllr

theorem case32lrlllrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) :=
  EmptyBox.join 4 3946 case32lrlllrll case32lrlllrlr

theorem case32lrlllrrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 29 60666) 5 26693) :=
  EmptyBox.join 3 28454 case32lrlllrrlll case32lrlllrrllr

theorem case32lrlllrrl : EmptyBox (config 13 32) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 29 60666) :=
  EmptyBox.join 5 26693 case32lrlllrrll case32lrlllrrlr

theorem case32lrlllrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) :=
  EmptyBox.join 29 60666 case32lrlllrrl case32lrlllrrr

theorem case32lrlllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) :=
  EmptyBox.join 29 31983 case32lrlllrl case32lrlllrr

theorem case32lrlll : EmptyBox (config 13 32) (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) :=
  EmptyBox.join 3 22496 case32lrllll case32lrlllr

theorem case32lrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) :=
  EmptyBox.join 20 13765 case32lrlll case32lrllr

theorem case32lrl : EmptyBox (config 13 32) (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) :=
  EmptyBox.join 29 74737 case32lrll case32lrlr

theorem case32lr : EmptyBox (config 13 32) (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) :=
  EmptyBox.join 4 9395 case32lrl case32lrr

theorem case32l : EmptyBox (config 13 32) (setHi (seed (config 13 32)) 4 21200) :=
  EmptyBox.join 5 19005 case32ll case32lr

theorem case32 : EmptyBox (config 13 32) (seed (config 13 32)) :=
  EmptyBox.join 4 21200 case32l case32r

theorem done32 : rejects (config 13 32) := EmptyBox.done case32

theorem done40 : rejects (config 13 40) := EmptyBox.done case40

theorem done42 : rejects (config 13 42) := EmptyBox.done case42

theorem done48 : rejects (config 13 48) := EmptyBox.done case48

theorem done56 : rejects (config 13 56) := EmptyBox.done case56

theorem case58ll : EmptyBox (config 13 58) (setHi (setHi (seed (config 13 58)) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case58lll case58llr

theorem case58l : EmptyBox (config 13 58) (setHi (seed (config 13 58)) 4 19005) :=
  EmptyBox.join 5 13763 case58ll case58lr

theorem case58 : EmptyBox (config 13 58) (seed (config 13 58)) :=
  EmptyBox.join 4 19005 case58l case58r

theorem done58 : rejects (config 13 58) := EmptyBox.done case58

theorem checked (j : Fin 64) (h : allowed (config 13 j.val)) : rejects (config 13 j.val) := by
  fin_cases j
  · exact done00
  · contradiction
  · exact done02
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done10
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done16
  · contradiction
  · exact done18
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done26
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done40
  · contradiction
  · exact done42
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done56
  · contradiction
  · exact done58
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
