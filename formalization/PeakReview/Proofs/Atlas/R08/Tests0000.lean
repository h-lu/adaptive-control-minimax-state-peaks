module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllll : EmptyBox (config 8 0) (setHi (setHi (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) := by
  apply EmptyBox.test case00lllllData
  decide +kernel

theorem case00llllrll : EmptyBox (config 8 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 2 23265) 5 26988) := by
  apply EmptyBox.test case00llllrllData
  decide +kernel

theorem case00llllrlr : EmptyBox (config 8 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 2 23265) 5 26988) := by
  apply EmptyBox.test case00llllrlrData
  decide +kernel

theorem case00llllrr : EmptyBox (config 8 0) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 2 23265) := by
  apply EmptyBox.test case00llllrrData
  decide +kernel

theorem case00lllrl : EmptyBox (config 8 0) (setHi (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) := by
  apply EmptyBox.test case00lllrlData
  decide +kernel

theorem case00lllrrlll : EmptyBox (config 8 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 29 32722) 5 25933) 2 23265) := by
  apply EmptyBox.test case00lllrrlllData
  decide +kernel

theorem case00lllrrllr : EmptyBox (config 8 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 29 32722) 5 25933) 2 23265) := by
  apply EmptyBox.test case00lllrrllrData
  decide +kernel

theorem case00lllrrlr : EmptyBox (config 8 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 29 32722) 5 25933) := by
  apply EmptyBox.test case00lllrrlrData
  decide +kernel

theorem case00lllrrr : EmptyBox (config 8 0) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 29 32722) := by
  apply EmptyBox.test case00lllrrrData
  decide +kernel

theorem case00llr : EmptyBox (config 8 0) (setLo (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) := by
  apply EmptyBox.test case00llrData
  decide +kernel

theorem case00lrl : EmptyBox (config 8 0) (setHi (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) := by
  apply EmptyBox.test case00lrlData
  decide +kernel

theorem case00lrrlll : EmptyBox (config 8 0) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26144) := by
  apply EmptyBox.test case00lrrlllData
  decide +kernel

theorem case00lrrllrl : EmptyBox (config 8 0) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26144) 4 14375) := by
  apply EmptyBox.test case00lrrllrlData
  decide +kernel

theorem case00lrrllrr : EmptyBox (config 8 0) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26144) 4 14375) := by
  apply EmptyBox.test case00lrrllrrData
  decide +kernel

theorem case00lrrlrl : EmptyBox (config 8 0) (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26988) := by
  apply EmptyBox.test case00lrrlrlData
  decide +kernel

theorem case00lrrlrrll : EmptyBox (config 8 0) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26988) 29 32722) 4 14375) := by
  apply EmptyBox.test case00lrrlrrllData
  decide +kernel

theorem case00lrrlrrlr : EmptyBox (config 8 0) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26988) 29 32722) 4 14375) := by
  apply EmptyBox.test case00lrrlrrlrData
  decide +kernel

theorem case00lrrlrrr : EmptyBox (config 8 0) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26988) 29 32722) := by
  apply EmptyBox.test case00lrrlrrrData
  decide +kernel

theorem case00lrrr : EmptyBox (config 8 0) (setLo (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) := by
  apply EmptyBox.test case00lrrrData
  decide +kernel

theorem case00rl : EmptyBox (config 8 0) (setHi (setLo (seed (config 8 0)) 4 19005) 5 19005) := by
  apply EmptyBox.test case00rlData
  decide +kernel

theorem case00rrl : EmptyBox (config 8 0) (setHi (setLo (setLo (seed (config 8 0)) 4 19005) 5 19005) 4 24785) := by
  apply EmptyBox.test case00rrlData
  decide +kernel

theorem case00rrr : EmptyBox (config 8 0) (setLo (setLo (setLo (seed (config 8 0)) 4 19005) 5 19005) 4 24785) := by
  apply EmptyBox.test case00rrrData
  decide +kernel

theorem case01llllllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) 2 21585) := by
  apply EmptyBox.test case01llllllllData
  decide +kernel

theorem case01lllllllrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) 2 21585) 28 80429) 4 7955) := by
  apply EmptyBox.test case01lllllllrllData
  decide +kernel

theorem case01lllllllrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) 2 21585) 28 80429) 4 7955) := by
  apply EmptyBox.test case01lllllllrlrData
  decide +kernel

theorem case01lllllllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) 2 21585) 28 80429) := by
  apply EmptyBox.test case01lllllllrrData
  decide +kernel

theorem case01llllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) := by
  apply EmptyBox.test case01llllllrData
  decide +kernel

theorem case01lllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) := by
  apply EmptyBox.test case01lllllrData
  decide +kernel

theorem case01llllrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) := by
  apply EmptyBox.test case01llllrllData
  decide +kernel

theorem case01llllrlrllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) := by
  apply EmptyBox.test case01llllrlrllllData
  decide +kernel

theorem case01llllrlrlllrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) 4 2766) := by
  apply EmptyBox.test case01llllrlrlllrllData
  decide +kernel

theorem case01llllrlrlllrlrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) 4 2766) 28 60572) 2 29377) := by
  apply EmptyBox.test case01llllrlrlllrlrllData
  decide +kernel

theorem case01llllrlrlllrlrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) 4 2766) 28 60572) 2 29377) := by
  apply EmptyBox.test case01llllrlrlllrlrlrData
  decide +kernel

theorem case01llllrlrlllrlrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) 4 2766) 28 60572) := by
  apply EmptyBox.test case01llllrlrlllrlrrData
  decide +kernel

theorem case01llllrlrlllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) := by
  apply EmptyBox.test case01llllrlrlllrrData
  decide +kernel

theorem case01llllrlrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) := by
  apply EmptyBox.test case01llllrlrllrData
  decide +kernel

theorem case01llllrlrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) := by
  apply EmptyBox.test case01llllrlrlrData
  decide +kernel

theorem case01llllrlrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) := by
  apply EmptyBox.test case01llllrlrrData
  decide +kernel

theorem case01llllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) := by
  apply EmptyBox.test case01llllrrData
  decide +kernel
