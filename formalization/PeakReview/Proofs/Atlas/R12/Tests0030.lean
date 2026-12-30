module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0030

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case16lllllllrrllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 4 6393) 5 3355) 3 25161) 28 92353) 2 5512) 4 8586) := by
  apply EmptyBox.test case16lllllllrrllrlData
  decide +kernel

theorem case16lllllllrrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 4 6393) 5 3355) 3 25161) 28 92353) 2 5512) 4 8586) := by
  apply EmptyBox.test case16lllllllrrllrrData
  decide +kernel

theorem case16lllllllrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 4 6393) 5 3355) 3 25161) 28 92353) := by
  apply EmptyBox.test case16lllllllrrlrData
  decide +kernel

theorem case16lllllllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 4 6393) 5 3355) 3 25161) := by
  apply EmptyBox.test case16lllllllrrrData
  decide +kernel

theorem case16llllllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 20 10454) 29 28728) := by
  apply EmptyBox.test case16llllllrllData
  decide +kernel

theorem case16llllllrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 20 10454) 29 28728) 4 6393) := by
  apply EmptyBox.test case16llllllrlrlData
  decide +kernel

theorem case16llllllrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 20 10454) 29 28728) 4 6393) 3 23312) := by
  apply EmptyBox.test case16llllllrlrrlData
  decide +kernel

theorem case16llllllrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 20 10454) 29 28728) 4 6393) 3 23312) := by
  apply EmptyBox.test case16llllllrlrrrData
  decide +kernel

theorem case16llllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 20 10454) := by
  apply EmptyBox.test case16llllllrrData
  decide +kernel

theorem case16lllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) := by
  apply EmptyBox.test case16lllllrlData
  decide +kernel

theorem case16lllllrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) := by
  apply EmptyBox.test case16lllllrrllData
  decide +kernel

theorem case16lllllrrlrllllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) := by
  apply EmptyBox.test case16lllllrrlrllllllData
  decide +kernel

theorem case16lllllrrlrlllllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) 2 7827) := by
  apply EmptyBox.test case16lllllrrlrlllllrllData
  decide +kernel

theorem case16lllllrrlrlllllrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) 2 7827) 29 16909) := by
  apply EmptyBox.test case16lllllrrlrlllllrlrlData
  decide +kernel

theorem case16lllllrrlrlllllrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) 2 7827) 29 16909) 4 12489) := by
  apply EmptyBox.test case16lllllrrlrlllllrlrrlData
  decide +kernel

theorem case16lllllrrlrlllllrlrrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) 2 7827) 29 16909) 4 12489) 3 21522) 29 26829) := by
  apply EmptyBox.test case16lllllrrlrlllllrlrrrllData
  decide +kernel

theorem case16lllllrrlrlllllrlrrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) 2 7827) 29 16909) 4 12489) 3 21522) 29 26829) 5 11790) := by
  apply EmptyBox.test case16lllllrrlrlllllrlrrrlrlData
  decide +kernel

theorem case16lllllrrlrlllllrlrrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) 2 7827) 29 16909) 4 12489) 3 21522) 29 26829) 5 11790) := by
  apply EmptyBox.test case16lllllrrlrlllllrlrrrlrrData
  decide +kernel

theorem case16lllllrrlrlllllrlrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) 2 7827) 29 16909) 4 12489) 3 21522) := by
  apply EmptyBox.test case16lllllrrlrlllllrlrrrrData
  decide +kernel

theorem case16lllllrrlrlllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 10136) 20 6606) := by
  apply EmptyBox.test case16lllllrrlrlllllrrData
  decide +kernel

theorem case16lllllrrlrllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 9032) := by
  apply EmptyBox.test case16lllllrrlrllllrlData
  decide +kernel

theorem case16lllllrrlrllllrrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 9032) 20 6386) 4 16338) 11 22318) 25 16382) := by
  apply EmptyBox.test case16lllllrrlrllllrrllllData
  decide +kernel

theorem case16lllllrrlrllllrrlllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 9032) 20 6386) 4 16338) 11 22318) 25 16382) 2 7827) := by
  apply EmptyBox.test case16lllllrrlrllllrrlllrlData
  decide +kernel

theorem case16lllllrrlrllllrrlllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 9032) 20 6386) 4 16338) 11 22318) 25 16382) 2 7827) := by
  apply EmptyBox.test case16lllllrrlrllllrrlllrrData
  decide +kernel

theorem case16lllllrrlrllllrrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 9032) 20 6386) 4 16338) 11 22318) := by
  apply EmptyBox.test case16lllllrrlrllllrrllrData
  decide +kernel

theorem case16lllllrrlrllllrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 9032) 20 6386) 4 16338) := by
  apply EmptyBox.test case16lllllrrlrllllrrlrData
  decide +kernel

theorem case16lllllrrlrllllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) 4 14406) 5 9032) 20 6386) := by
  apply EmptyBox.test case16lllllrrlrllllrrrData
  decide +kernel

theorem case16lllllrrlrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) 28 92353) := by
  apply EmptyBox.test case16lllllrrlrlllrData
  decide +kernel

theorem case16lllllrrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 3 23695) := by
  apply EmptyBox.test case16lllllrrlrllrData
  decide +kernel

theorem case16lllllrrlrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) := by
  apply EmptyBox.test case16lllllrrlrlrlData
  decide +kernel

theorem case16lllllrrlrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) := by
  apply EmptyBox.test case16lllllrrlrlrrlData
  decide +kernel

theorem case16lllllrrlrlrrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) := by
  apply EmptyBox.test case16lllllrrlrlrrrllData
  decide +kernel

theorem case16lllllrrlrlrrrlrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) 29 42041) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrllData
  decide +kernel

theorem case16lllllrrlrlrrrlrlrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) 29 42041) 11 21718) 4 16601) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrlrllData
  decide +kernel

theorem case16lllllrrlrlrrrlrlrlrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) 29 42041) 11 21718) 4 16601) 20 6757) 28 90807) 4 17611) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrlrlrlllData
  decide +kernel

theorem case16lllllrrlrlrrrlrlrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) 29 42041) 11 21718) 4 16601) 20 6757) 28 90807) 4 17611) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrlrlrllrData
  decide +kernel

theorem case16lllllrrlrlrrrlrlrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) 29 42041) 11 21718) 4 16601) 20 6757) 28 90807) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrlrlrlrData
  decide +kernel

theorem case16lllllrrlrlrrrlrlrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) 29 42041) 11 21718) 4 16601) 20 6757) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrlrlrrData
  decide +kernel

theorem case16lllllrrlrlrrrlrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) 29 42041) 11 21718) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrlrrData
  decide +kernel

theorem case16lllllrrlrlrrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) 4 14860) 3 20325) := by
  apply EmptyBox.test case16lllllrrlrlrrrlrrData
  decide +kernel

theorem case16lllllrrlrlrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) 5 13392) 29 28728) 29 37154) 3 22192) := by
  apply EmptyBox.test case16lllllrrlrlrrrrData
  decide +kernel

theorem case16lllllrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) 2 5512) 20 10571) := by
  apply EmptyBox.test case16lllllrrlrrData
  decide +kernel

theorem case16lllllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 5640) 3 27553) := by
  apply EmptyBox.test case16lllllrrrData
  decide +kernel

theorem case16llllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) := by
  apply EmptyBox.test case16llllrData
  decide +kernel

theorem case16lllrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 5 6393) := by
  apply EmptyBox.test case16lllrlllllData
  decide +kernel

theorem case16lllrllllrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 5 6393) 20 5883) 3 25887) 4 3708) := by
  apply EmptyBox.test case16lllrllllrlllData
  decide +kernel

theorem case16lllrllllrllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 5 6393) 20 5883) 3 25887) 4 3708) 5 9078) := by
  apply EmptyBox.test case16lllrllllrllrlData
  decide +kernel

theorem case16lllrllllrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 5 6393) 20 5883) 3 25887) 4 3708) 5 9078) := by
  apply EmptyBox.test case16lllrllllrllrrData
  decide +kernel

theorem case16lllrllllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 5 6393) 20 5883) 3 25887) := by
  apply EmptyBox.test case16lllrllllrlrData
  decide +kernel

theorem case16lllrllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 5 6393) 20 5883) := by
  apply EmptyBox.test case16lllrllllrrData
  decide +kernel

theorem case16lllrlllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 3 27550) 5 3668) := by
  apply EmptyBox.test case16lllrlllrllData
  decide +kernel

theorem case16lllrlllrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 3 27550) 5 3668) 5 7934) := by
  apply EmptyBox.test case16lllrlllrlrlData
  decide +kernel

theorem case16lllrlllrlrrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 3 27550) 5 3668) 5 7934) 4 8556) 3 21295) 20 4010) 2 13138) := by
  apply EmptyBox.test case16lllrlllrlrrllllData
  decide +kernel

theorem case16lllrlllrlrrlllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 3 27550) 5 3668) 5 7934) 4 8556) 3 21295) 20 4010) 2 13138) 11 16475) 4 7301) := by
  apply EmptyBox.test case16lllrlllrlrrlllrllData
  decide +kernel

theorem case16lllrlllrlrrlllrlrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 3 27550) 5 3668) 5 7934) 4 8556) 3 21295) 20 4010) 2 13138) 11 16475) 4 7301) 2 15021) 19 4742) 3 19232) := by
  apply EmptyBox.test case16lllrlllrlrrlllrlrlllData
  decide +kernel

theorem case16lllrlllrlrrlllrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 3 27550) 5 3668) 5 7934) 4 8556) 3 21295) 20 4010) 2 13138) 11 16475) 4 7301) 2 15021) 19 4742) 3 19232) := by
  apply EmptyBox.test case16lllrlllrlrrlllrlrllrData
  decide +kernel

theorem case16lllrlllrlrrlllrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 4 6393) 3 27550) 5 3668) 5 7934) 4 8556) 3 21295) 20 4010) 2 13138) 11 16475) 4 7301) 2 15021) 19 4742) := by
  apply EmptyBox.test case16lllrlllrlrrlllrlrlrData
  decide +kernel
