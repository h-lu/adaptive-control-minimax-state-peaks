module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0046

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case32lllllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 2 25889) 29 48790) 5 19005) := by
  apply EmptyBox.test case32lllllrData
  decide +kernel

theorem case32llllrllll : EmptyBox (config 20 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 2 25889) 29 48790) 29 80429) 5 18805) 20 8918) 4 7982) := by
  apply EmptyBox.test case32llllrllllData
  decide +kernel

theorem case32llllrlllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 2 25889) 29 48790) 29 80429) 5 18805) 20 8918) 4 7982) := by
  apply EmptyBox.test case32llllrlllrData
  decide +kernel

theorem case32llllrllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 2 25889) 29 48790) 29 80429) 5 18805) 20 8918) := by
  apply EmptyBox.test case32llllrllrData
  decide +kernel

theorem case32llllrlr : EmptyBox (config 20 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 2 25889) 29 48790) 29 80429) 5 18805) := by
  apply EmptyBox.test case32llllrlrData
  decide +kernel

theorem case32llllrr : EmptyBox (config 20 32) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 2 25889) 29 48790) 29 80429) := by
  apply EmptyBox.test case32llllrrData
  decide +kernel

theorem case32lllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 2 25889) := by
  apply EmptyBox.test case32lllrData
  decide +kernel

theorem case32llrlllllll : EmptyBox (config 20 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 29 48294) 5 6393) := by
  apply EmptyBox.test case32llrlllllllData
  decide +kernel

theorem case32llrllllllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 29 48294) 5 6393) := by
  apply EmptyBox.test case32llrllllllrData
  decide +kernel

theorem case32llrlllllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 29 48294) := by
  apply EmptyBox.test case32llrlllllrData
  decide +kernel

theorem case32llrllllrllll : EmptyBox (config 20 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 4 4381) 2 23265) := by
  apply EmptyBox.test case32llrllllrllllData
  decide +kernel

theorem case32llrllllrlllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 4 4381) 2 23265) := by
  apply EmptyBox.test case32llrllllrlllrData
  decide +kernel

theorem case32llrllllrllrll : EmptyBox (config 20 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 4 4381) 2 24690) 5 15653) := by
  apply EmptyBox.test case32llrllllrllrllData
  decide +kernel

theorem case32llrllllrllrlr : EmptyBox (config 20 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 4 4381) 2 24690) 5 15653) := by
  apply EmptyBox.test case32llrllllrllrlrData
  decide +kernel

theorem case32llrllllrllrr : EmptyBox (config 20 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 4 4381) 2 24690) := by
  apply EmptyBox.test case32llrllllrllrrData
  decide +kernel

theorem case32llrllllrlrlll : EmptyBox (config 20 32) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 2 23265) 5 15653) 4 4096) := by
  apply EmptyBox.test case32llrllllrlrlllData
  decide +kernel

theorem case32llrllllrlrllrlll : EmptyBox (config 20 32) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 2 23265) 5 15653) 4 4096) 29 43914) 20 6638) 5 13708) := by
  apply EmptyBox.test case32llrllllrlrllrlllData
  decide +kernel

theorem case32llrllllrlrllrllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 2 23265) 5 15653) 4 4096) 29 43914) 20 6638) 5 13708) := by
  apply EmptyBox.test case32llrllllrlrllrllrData
  decide +kernel

theorem case32llrllllrlrllrlr : EmptyBox (config 20 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 2 23265) 5 15653) 4 4096) 29 43914) 20 6638) := by
  apply EmptyBox.test case32llrllllrlrllrlrData
  decide +kernel

theorem case32llrllllrlrllrr : EmptyBox (config 20 32) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 2 23265) 5 15653) 4 4096) 29 43914) := by
  apply EmptyBox.test case32llrllllrlrllrrData
  decide +kernel

theorem case32llrllllrlrlr : EmptyBox (config 20 32) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 2 23265) 5 15653) := by
  apply EmptyBox.test case32llrllllrlrlrData
  decide +kernel

theorem case32llrllllrlrr : EmptyBox (config 20 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) 29 31221) 2 23265) := by
  apply EmptyBox.test case32llrllllrlrrData
  decide +kernel

theorem case32llrllllrr : EmptyBox (config 20 32) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) 5 11023) 28 70823) := by
  apply EmptyBox.test case32llrllllrrData
  decide +kernel

theorem case32llrlllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) 20 9616) := by
  apply EmptyBox.test case32llrlllrData
  decide +kernel

theorem case32llrllr : EmptyBox (config 20 32) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) 4 7982) := by
  apply EmptyBox.test case32llrllrData
  decide +kernel

theorem case32llrlr : EmptyBox (config 20 32) (setLo (setHi (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) 5 19005) := by
  apply EmptyBox.test case32llrlrData
  decide +kernel

theorem case32llrr : EmptyBox (config 20 32) (setLo (setLo (setHi (setHi (seed (config 20 32)) 4 19005) 20 16553) 3 25887) 29 68485) := by
  apply EmptyBox.test case32llrrData
  decide +kernel

theorem case32lr : EmptyBox (config 20 32) (setLo (setHi (seed (config 20 32)) 4 19005) 20 16553) := by
  apply EmptyBox.test case32lrData
  decide +kernel

theorem case32r : EmptyBox (config 20 32) (setLo (seed (config 20 32)) 4 19005) := by
  apply EmptyBox.test case32rData
  decide +kernel

theorem case33lllllll : EmptyBox (config 20 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 19006) 2 20903) := by
  apply EmptyBox.test case33lllllllData
  decide +kernel

theorem case33llllllrlll : EmptyBox (config 20 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 19006) 2 20903) 3 23753) 28 80619) 4 9285) := by
  apply EmptyBox.test case33llllllrlllData
  decide +kernel

theorem case33llllllrllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 19006) 2 20903) 3 23753) 28 80619) 4 9285) := by
  apply EmptyBox.test case33llllllrllrData
  decide +kernel

theorem case33llllllrlr : EmptyBox (config 20 33) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 19006) 2 20903) 3 23753) 28 80619) := by
  apply EmptyBox.test case33llllllrlrData
  decide +kernel

theorem case33llllllrr : EmptyBox (config 20 33) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 19006) 2 20903) 3 23753) := by
  apply EmptyBox.test case33llllllrrData
  decide +kernel

theorem case33lllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 19006) := by
  apply EmptyBox.test case33lllllrData
  decide +kernel

theorem case33llllrll : EmptyBox (config 20 33) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 20572) 5 8934) := by
  apply EmptyBox.test case33llllrllData
  decide +kernel

theorem case33llllrlrll : EmptyBox (config 20 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 20572) 5 8934) 11 22897) 4 8157) := by
  apply EmptyBox.test case33llllrlrllData
  decide +kernel

theorem case33llllrlrlr : EmptyBox (config 20 33) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 20572) 5 8934) 11 22897) 4 8157) := by
  apply EmptyBox.test case33llllrlrlrData
  decide +kernel

theorem case33llllrlrr : EmptyBox (config 20 33) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 20572) 5 8934) 11 22897) := by
  apply EmptyBox.test case33llllrlrrData
  decide +kernel

theorem case33llllrr : EmptyBox (config 20 33) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) 2 24176) 10 20572) := by
  apply EmptyBox.test case33llllrrData
  decide +kernel

theorem case33lllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 17121) := by
  apply EmptyBox.test case33lllrData
  decide +kernel

theorem case33llrlllllll : EmptyBox (config 20 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 23415) 5 7982) := by
  apply EmptyBox.test case33llrlllllllData
  decide +kernel

theorem case33llrllllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 23415) 5 7982) := by
  apply EmptyBox.test case33llrllllllrData
  decide +kernel

theorem case33llrlllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 23415) := by
  apply EmptyBox.test case33llrlllllrData
  decide +kernel

theorem case33llrllllrllllllll : EmptyBox (config 20 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 4 15246) 29 66766) 20 5376) 28 83589) 2 21595) := by
  apply EmptyBox.test case33llrllllrllllllllData
  decide +kernel

theorem case33llrllllrlllllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 4 15246) 29 66766) 20 5376) 28 83589) 2 21595) := by
  apply EmptyBox.test case33llrllllrlllllllrData
  decide +kernel

theorem case33llrllllrllllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 4 15246) 29 66766) 20 5376) 28 83589) := by
  apply EmptyBox.test case33llrllllrllllllrData
  decide +kernel

theorem case33llrllllrlllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 4 15246) 29 66766) 20 5376) := by
  apply EmptyBox.test case33llrllllrlllllrData
  decide +kernel

theorem case33llrllllrllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 4 15246) 29 66766) := by
  apply EmptyBox.test case33llrllllrllllrData
  decide +kernel

theorem case33llrllllrlllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 4 15246) := by
  apply EmptyBox.test case33llrllllrlllrData
  decide +kernel

theorem case33llrllllrllrllllll : EmptyBox (config 20 33) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 29 76722) 4 12612) 28 67477) 5 14384) 29 64618) 2 21896) := by
  apply EmptyBox.test case33llrllllrllrllllllData
  decide +kernel

theorem case33llrllllrllrlllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 29 76722) 4 12612) 28 67477) 5 14384) 29 64618) 2 21896) := by
  apply EmptyBox.test case33llrllllrllrlllllrData
  decide +kernel

theorem case33llrllllrllrllllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 29 76722) 4 12612) 28 67477) 5 14384) 29 64618) := by
  apply EmptyBox.test case33llrllllrllrllllrData
  decide +kernel

theorem case33llrllllrllrlllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 29 76722) 4 12612) 28 67477) 5 14384) := by
  apply EmptyBox.test case33llrllllrllrlllrData
  decide +kernel

theorem case33llrllllrllrllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 29 76722) 4 12612) 28 67477) := by
  apply EmptyBox.test case33llrllllrllrllrData
  decide +kernel

theorem case33llrllllrllrlr : EmptyBox (config 20 33) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 29 76722) 4 12612) := by
  apply EmptyBox.test case33llrllllrllrlrData
  decide +kernel

theorem case33llrllllrllrr : EmptyBox (config 20 33) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) 5 11023) 29 76722) := by
  apply EmptyBox.test case33llrllllrllrrData
  decide +kernel

theorem case33llrllllrlr : EmptyBox (config 20 33) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) 19 16774) := by
  apply EmptyBox.test case33llrllllrlrData
  decide +kernel

theorem case33llrllllrr : EmptyBox (config 20 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) 4 7982) 3 21151) := by
  apply EmptyBox.test case33llrllllrrData
  decide +kernel

theorem case33llrlllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) 20 9092) := by
  apply EmptyBox.test case33llrlllrData
  decide +kernel

theorem case33llrllr : EmptyBox (config 20 33) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 29 92077) := by
  apply EmptyBox.test case33llrllrData
  decide +kernel

theorem case33llrlrlllllll : EmptyBox (config 20 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 20 33)) 20 21756) 4 19005) 29 48790) 5 19005) 2 25887) 20 9850) 4 7982) 3 24835) 11 22264) 5 10884) 28 67392) 4 4303) := by
  apply EmptyBox.test case33llrlrlllllllData
  decide +kernel
