module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0102

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case48lllrllrlrllrrllrllrrrrrrllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) 25 10985) 25 16386) 29 42867) 2 11818) 28 92030) 2 12708) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrrrllrlrData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrrrrllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) 25 10985) 25 16386) 29 42867) 2 11818) 28 92030) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrrrllrrData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrrrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) 25 10985) 25 16386) 29 42867) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrrrlrData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrrrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) 25 10985) 25 16386) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrrrrData
  decide +kernel

theorem case48lllrllrlrllrrllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) := by
  apply EmptyBox.test case48lllrllrlrllrrllrlrData
  decide +kernel

theorem case48lllrllrlrllrrllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) := by
  apply EmptyBox.test case48lllrllrlrllrrllrrData
  decide +kernel

theorem case48lllrllrlrllrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) := by
  apply EmptyBox.test case48lllrllrlrllrrlrData
  decide +kernel

theorem case48lllrllrlrllrrrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 7131) 29 42041) 20 3000) := by
  apply EmptyBox.test case48lllrllrlrllrrrlllData
  decide +kernel

theorem case48lllrllrlrllrrrllrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 7131) 29 42041) 20 3000) 3 20853) := by
  apply EmptyBox.test case48lllrllrlrllrrrllrlData
  decide +kernel

theorem case48lllrllrlrllrrrllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 7131) 29 42041) 20 3000) 3 20853) := by
  apply EmptyBox.test case48lllrllrlrllrrrllrrData
  decide +kernel

theorem case48lllrllrlrllrrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 7131) 29 42041) := by
  apply EmptyBox.test case48lllrllrlrllrrrlrData
  decide +kernel

theorem case48lllrllrlrllrrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 7131) := by
  apply EmptyBox.test case48lllrllrlrllrrrrData
  decide +kernel

theorem case48lllrllrlrlrllll : EmptyBox (config 12 48) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 29 28728) := by
  apply EmptyBox.test case48lllrllrlrlrllllData
  decide +kernel

theorem case48lllrllrlrlrlllrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 29 28728) 29 37154) 5 13708) := by
  apply EmptyBox.test case48lllrllrlrlrlllrllData
  decide +kernel

theorem case48lllrllrlrlrlllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 29 28728) 29 37154) 5 13708) := by
  apply EmptyBox.test case48lllrllrlrlrlllrlrData
  decide +kernel

theorem case48lllrllrlrlrlllrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 29 28728) 29 37154) 5 13140) := by
  apply EmptyBox.test case48lllrllrlrlrlllrrlData
  decide +kernel

theorem case48lllrllrlrlrlllrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 29 28728) 29 37154) 5 13140) := by
  apply EmptyBox.test case48lllrllrlrlrlllrrrData
  decide +kernel

theorem case48lllrllrlrlrllrllll : EmptyBox (config 12 48) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 19 6068) 4 9507) := by
  apply EmptyBox.test case48lllrllrlrlrllrllllData
  decide +kernel

theorem case48lllrllrlrlrllrlllrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 19 6068) 4 9507) 20 4017) 2 14709) 29 15927) := by
  apply EmptyBox.test case48lllrllrlrlrllrlllrlllData
  decide +kernel

theorem case48lllrllrlrlrllrlllrllrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 19 6068) 4 9507) 20 4017) 2 14709) 29 15927) 3 18942) := by
  apply EmptyBox.test case48lllrllrlrlrllrlllrllrlData
  decide +kernel

theorem case48lllrllrlrlrllrlllrllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 19 6068) 4 9507) 20 4017) 2 14709) 29 15927) 3 18942) := by
  apply EmptyBox.test case48lllrllrlrlrllrlllrllrrData
  decide +kernel

theorem case48lllrllrlrlrllrlllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 19 6068) 4 9507) 20 4017) 2 14709) := by
  apply EmptyBox.test case48lllrllrlrlrllrlllrlrData
  decide +kernel

theorem case48lllrllrlrlrllrlllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 19 6068) 4 9507) 20 4017) := by
  apply EmptyBox.test case48lllrllrlrlrllrlllrrData
  decide +kernel

theorem case48lllrllrlrlrllrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 19 6068) := by
  apply EmptyBox.test case48lllrllrlrlrllrllrData
  decide +kernel

theorem case48lllrllrlrlrllrlrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 20 5003) := by
  apply EmptyBox.test case48lllrllrlrlrllrlrlData
  decide +kernel

theorem case48lllrllrlrlrllrlrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 20795) 20 5003) := by
  apply EmptyBox.test case48lllrllrlrlrllrlrrData
  decide +kernel

theorem case48lllrllrlrlrllrrlllll : EmptyBox (config 12 48) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 20 5111) 28 94751) 2 14811) 29 16782) := by
  apply EmptyBox.test case48lllrllrlrlrllrrlllllData
  decide +kernel

theorem case48lllrllrlrlrllrrllllrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 20 5111) 28 94751) 2 14811) 29 16782) 29 35347) := by
  apply EmptyBox.test case48lllrllrlrlrllrrllllrlData
  decide +kernel

theorem case48lllrllrlrlrllrrllllrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 20 5111) 28 94751) 2 14811) 29 16782) 29 35347) 29 40993) := by
  apply EmptyBox.test case48lllrllrlrlrllrrllllrrlData
  decide +kernel

theorem case48lllrllrlrlrllrrllllrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 20 5111) 28 94751) 2 14811) 29 16782) 29 35347) 29 40993) := by
  apply EmptyBox.test case48lllrllrlrlrllrrllllrrrData
  decide +kernel

theorem case48lllrllrlrlrllrrlllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 20 5111) 28 94751) 2 14811) := by
  apply EmptyBox.test case48lllrllrlrlrllrrlllrData
  decide +kernel

theorem case48lllrllrlrlrllrrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 20 5111) 28 94751) := by
  apply EmptyBox.test case48lllrllrlrlrllrrllrData
  decide +kernel

theorem case48lllrllrlrlrllrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 20 5111) := by
  apply EmptyBox.test case48lllrllrlrlrllrrlrData
  decide +kernel

theorem case48lllrllrlrlrllrrrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 28 94751) 19 8737) 29 28728) := by
  apply EmptyBox.test case48lllrllrlrlrllrrrlllData
  decide +kernel

theorem case48lllrllrlrlrllrrrllrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 28 94751) 19 8737) 29 28728) 2 15045) 29 37154) := by
  apply EmptyBox.test case48lllrllrlrlrllrrrllrllData
  decide +kernel

theorem case48lllrllrlrlrllrrrllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 28 94751) 19 8737) 29 28728) 2 15045) 29 37154) := by
  apply EmptyBox.test case48lllrllrlrlrllrrrllrlrData
  decide +kernel

theorem case48lllrllrlrlrllrrrllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 28 94751) 19 8737) 29 28728) 2 15045) := by
  apply EmptyBox.test case48lllrllrlrlrllrrrllrrData
  decide +kernel

theorem case48lllrllrlrlrllrrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 28 94751) 19 8737) := by
  apply EmptyBox.test case48lllrllrlrlrllrrrlrData
  decide +kernel

theorem case48lllrllrlrlrllrrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 4 8409) 5 13291) 3 21230) 28 94751) := by
  apply EmptyBox.test case48lllrllrlrlrllrrrrData
  decide +kernel

theorem case48lllrllrlrlrlrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) := by
  apply EmptyBox.test case48lllrllrlrlrlrlData
  decide +kernel

theorem case48lllrllrlrlrlrrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) := by
  apply EmptyBox.test case48lllrllrlrlrlrrllData
  decide +kernel

theorem case48lllrllrlrlrlrrlrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) 4 9078) := by
  apply EmptyBox.test case48lllrllrlrlrlrrlrlData
  decide +kernel

theorem case48lllrllrlrlrlrrlrrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) 4 9078) 2 15170) 20 2854) := by
  apply EmptyBox.test case48lllrllrlrlrlrrlrrllData
  decide +kernel

theorem case48lllrllrlrlrlrrlrrlrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) 4 9078) 2 15170) 20 2854) 5 17597) 2 14466) 3 23266) := by
  apply EmptyBox.test case48lllrllrlrlrlrrlrrlrlllData
  decide +kernel

theorem case48lllrllrlrlrlrrlrrlrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) 4 9078) 2 15170) 20 2854) 5 17597) 2 14466) 3 23266) := by
  apply EmptyBox.test case48lllrllrlrlrlrrlrrlrllrData
  decide +kernel

theorem case48lllrllrlrlrlrrlrrlrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) 4 9078) 2 15170) 20 2854) 5 17597) 2 14466) := by
  apply EmptyBox.test case48lllrllrlrlrlrrlrrlrlrData
  decide +kernel

theorem case48lllrllrlrlrlrrlrrlrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) 4 9078) 2 15170) 20 2854) 5 17597) := by
  apply EmptyBox.test case48lllrllrlrlrlrrlrrlrrData
  decide +kernel

theorem case48lllrllrlrlrlrrlrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 20 7443) 5 15653) 29 28728) 29 37154) 3 21230) 4 9078) 2 15170) := by
  apply EmptyBox.test case48lllrllrlrlrlrrlrrrData
  decide +kernel
