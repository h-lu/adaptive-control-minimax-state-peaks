module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0010

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case11lllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 20 9835) 29 48790) := by
  apply EmptyBox.test case11lllrlrData
  decide +kernel

theorem case11lllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 20 9835) := by
  apply EmptyBox.test case11lllrrData
  decide +kernel

theorem case11llrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) := by
  apply EmptyBox.test case11llrllData
  decide +kernel

theorem case11llrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) := by
  apply EmptyBox.test case11llrlrllData
  decide +kernel

theorem case11llrlrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) := by
  apply EmptyBox.test case11llrlrlrllData
  decide +kernel

theorem case11llrlrlrlrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) := by
  apply EmptyBox.test case11llrlrlrlrlllData
  decide +kernel

theorem case11llrlrlrlrllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) 29 87501) 3 11011) := by
  apply EmptyBox.test case11llrlrlrlrllrllData
  decide +kernel

theorem case11llrlrlrlrllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) 29 87501) 3 11011) 2 28110) := by
  apply EmptyBox.test case11llrlrlrlrllrlrlData
  decide +kernel

theorem case11llrlrlrlrllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) 29 87501) 3 11011) 2 28110) := by
  apply EmptyBox.test case11llrlrlrlrllrlrrData
  decide +kernel

theorem case11llrlrlrlrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) 29 87501) := by
  apply EmptyBox.test case11llrlrlrlrllrrData
  decide +kernel

theorem case11llrlrlrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) := by
  apply EmptyBox.test case11llrlrlrlrlrData
  decide +kernel

theorem case11llrlrlrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) := by
  apply EmptyBox.test case11llrlrlrlrrData
  decide +kernel

theorem case11llrlrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) := by
  apply EmptyBox.test case11llrlrlrrData
  decide +kernel

theorem case11llrlrrllllllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) 20 7104) 3 11524) := by
  apply EmptyBox.test case11llrlrrllllllllData
  decide +kernel

theorem case11llrlrrlllllllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) 20 7104) 3 11524) 2 20375) := by
  apply EmptyBox.test case11llrlrrlllllllrlData
  decide +kernel

theorem case11llrlrrlllllllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) 20 7104) 3 11524) 2 20375) := by
  apply EmptyBox.test case11llrlrrlllllllrrData
  decide +kernel

theorem case11llrlrrllllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) 20 7104) := by
  apply EmptyBox.test case11llrlrrllllllrData
  decide +kernel

theorem case11llrlrrlllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) := by
  apply EmptyBox.test case11llrlrrlllllrData
  decide +kernel

theorem case11llrlrrllllrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 20 8659) 29 28728) := by
  apply EmptyBox.test case11llrlrrllllrlllData
  decide +kernel

theorem case11llrlrrllllrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 20 8659) 29 28728) 2 27256) := by
  apply EmptyBox.test case11llrlrrllllrllrlData
  decide +kernel

theorem case11llrlrrllllrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 20 8659) 29 28728) 2 27256) := by
  apply EmptyBox.test case11llrlrrllllrllrrData
  decide +kernel

theorem case11llrlrrllllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 20 8659) := by
  apply EmptyBox.test case11llrlrrllllrlrData
  decide +kernel

theorem case11llrlrrllllrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) := by
  apply EmptyBox.test case11llrlrrllllrrlData
  decide +kernel

theorem case11llrlrrllllrrrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) 2 27256) 29 28728) := by
  apply EmptyBox.test case11llrlrrllllrrrlllData
  decide +kernel

theorem case11llrlrrllllrrrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) 2 27256) 29 28728) 2 24941) := by
  apply EmptyBox.test case11llrlrrllllrrrllrlData
  decide +kernel

theorem case11llrlrrllllrrrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) 2 27256) 29 28728) 2 24941) := by
  apply EmptyBox.test case11llrlrrllllrrrllrrData
  decide +kernel

theorem case11llrlrrllllrrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) 2 27256) := by
  apply EmptyBox.test case11llrlrrllllrrrlrData
  decide +kernel

theorem case11llrlrrllllrrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) := by
  apply EmptyBox.test case11llrlrrllllrrrrData
  decide +kernel

theorem case11llrlrrlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) := by
  apply EmptyBox.test case11llrlrrlllrData
  decide +kernel

theorem case11llrlrrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) := by
  apply EmptyBox.test case11llrlrrllrData
  decide +kernel

theorem case11llrlrrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 29 27992) := by
  apply EmptyBox.test case11llrlrrlrllData
  decide +kernel

theorem case11llrlrrlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 29 27992) 2 23265) := by
  apply EmptyBox.test case11llrlrrlrlrlData
  decide +kernel

theorem case11llrlrrlrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 29 27992) 2 23265) := by
  apply EmptyBox.test case11llrlrrlrlrrData
  decide +kernel

theorem case11llrlrrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 3 8809) := by
  apply EmptyBox.test case11llrlrrlrrlData
  decide +kernel

theorem case11llrlrrlrrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 3 8809) 2 23265) := by
  apply EmptyBox.test case11llrlrrlrrrlData
  decide +kernel

theorem case11llrlrrlrrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 3 8809) 2 23265) := by
  apply EmptyBox.test case11llrlrrlrrrrData
  decide +kernel

theorem case11llrlrrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) := by
  apply EmptyBox.test case11llrlrrrllData
  decide +kernel

theorem case11llrlrrrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) := by
  apply EmptyBox.test case11llrlrrrlrlData
  decide +kernel

theorem case11llrlrrrlrrllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) 4 15573) 20 8425) 5 15653) := by
  apply EmptyBox.test case11llrlrrrlrrllllData
  decide +kernel

theorem case11llrlrrrlrrlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) 4 15573) 20 8425) 5 15653) := by
  apply EmptyBox.test case11llrlrrrlrrlllrData
  decide +kernel

theorem case11llrlrrrlrrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) 4 15573) 20 8425) := by
  apply EmptyBox.test case11llrlrrrlrrllrData
  decide +kernel

theorem case11llrlrrrlrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) 4 15573) := by
  apply EmptyBox.test case11llrlrrrlrrlrData
  decide +kernel

theorem case11llrlrrrlrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) := by
  apply EmptyBox.test case11llrlrrrlrrrData
  decide +kernel

theorem case11llrlrrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) := by
  apply EmptyBox.test case11llrlrrrrData
  decide +kernel

theorem case11llrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) := by
  apply EmptyBox.test case11llrrData
  decide +kernel

theorem case11lrllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) := by
  apply EmptyBox.test case11lrllllData
  decide +kernel

theorem case11lrlllrllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) := by
  apply EmptyBox.test case11lrlllrllllData
  decide +kernel

theorem case11lrlllrlllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) 4 23187) 3 5171) := by
  apply EmptyBox.test case11lrlllrlllrllData
  decide +kernel

theorem case11lrlllrlllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) 4 23187) 3 5171) 5 15653) := by
  apply EmptyBox.test case11lrlllrlllrlrlData
  decide +kernel

theorem case11lrlllrlllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) 4 23187) 3 5171) 5 15653) := by
  apply EmptyBox.test case11lrlllrlllrlrrData
  decide +kernel

theorem case11lrlllrlllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) 4 23187) := by
  apply EmptyBox.test case11lrlllrlllrrData
  decide +kernel

theorem case11lrlllrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) := by
  apply EmptyBox.test case11lrlllrllrData
  decide +kernel

theorem case11lrlllrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) 3 4969) := by
  apply EmptyBox.test case11lrlllrlrllData
  decide +kernel

theorem case11lrlllrlrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) 3 4969) 29 56260) 4 22595) := by
  apply EmptyBox.test case11lrlllrlrlrllData
  decide +kernel

theorem case11lrlllrlrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) 3 4969) 29 56260) 4 22595) := by
  apply EmptyBox.test case11lrlllrlrlrlrData
  decide +kernel

theorem case11lrlllrlrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) 3 4969) 29 56260) := by
  apply EmptyBox.test case11lrlllrlrlrrData
  decide +kernel
