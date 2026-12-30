module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0101

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case48lllrllrlrllrrllllrllllrrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 20 4608) 5 12431) 20 2018) 4 9078) 19 3005) 28 90860) 5 11614) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrllllrrrlrData
  decide +kernel

theorem case48lllrllrlrllrrllllrllllrrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 20 4608) 5 12431) 20 2018) 4 9078) 19 3005) 28 90860) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrllllrrrrData
  decide +kernel

theorem case48lllrllrlrllrrllllrlllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 20 4608) 5 12431) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlllrData
  decide +kernel

theorem case48lllrllrlrllrrllllrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 20 4608) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrllrData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrlData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) 19 3005) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrrlData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrrrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) 19 3005) 5 12431) 20 4271) 25 10679) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrrrlllData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrrrllrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) 19 3005) 5 12431) 20 4271) 25 10679) 25 16386) 5 11614) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrrrllrllData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrrrllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) 19 3005) 5 12431) 20 4271) 25 10679) 25 16386) 5 11614) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrrrllrlrData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrrrllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) 19 3005) 5 12431) 20 4271) 25 10679) 25 16386) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrrrllrrData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) 19 3005) 5 12431) 20 4271) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrrrlrData
  decide +kernel

theorem case48lllrllrlrllrrllllrlrrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) 3 18731) 4 9078) 19 3005) 5 12431) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrlrrrrData
  decide +kernel

theorem case48lllrllrlrllrrllllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 29 42041) 19 6963) := by
  apply EmptyBox.test case48lllrllrlrllrrllllrrData
  decide +kernel

theorem case48lllrllrlrllrrlllrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) 4 9078) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrlllData
  decide +kernel

theorem case48lllrllrlrllrrlllrllrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) 4 9078) 29 42681) 4 9899) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrllrllData
  decide +kernel

theorem case48lllrllrlrllrrlllrllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) 4 9078) 29 42681) 4 9899) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrllrlrData
  decide +kernel

theorem case48lllrllrlrllrrlllrllrrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) 4 9078) 29 42681) 19 5720) 3 18731) 2 12522) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrllrrlllData
  decide +kernel

theorem case48lllrllrlrllrrlllrllrrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) 4 9078) 29 42681) 19 5720) 3 18731) 2 12522) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrllrrllrData
  decide +kernel

theorem case48lllrllrlrllrrlllrllrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) 4 9078) 29 42681) 19 5720) 3 18731) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrllrrlrData
  decide +kernel

theorem case48lllrllrlrllrrlllrllrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) 4 9078) 29 42681) 19 5720) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrllrrrData
  decide +kernel

theorem case48lllrllrlrllrrlllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 20 4295) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrlrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrlllData
  decide +kernel

theorem case48lllrllrlrllrrlllrrllrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) 25 12497) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrllrlData
  decide +kernel

theorem case48lllrllrlrllrrlllrrllrrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) 25 12497) 25 16386) 4 9078) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrllrrllData
  decide +kernel

theorem case48lllrllrlrllrrlllrrllrrlrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) 25 12497) 25 16386) 4 9078) 20 4491) 28 91603) 5 13417) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrllrrlrlllData
  decide +kernel

theorem case48lllrllrlrllrrlllrrllrrlrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) 25 12497) 25 16386) 4 9078) 20 4491) 28 91603) 5 13417) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrllrrlrllrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrllrrlrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) 25 12497) 25 16386) 4 9078) 20 4491) 28 91603) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrllrrlrlrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrllrrlrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) 25 12497) 25 16386) 4 9078) 20 4491) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrllrrlrrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrllrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) 3 18731) 25 12497) 25 16386) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrllrrrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 5931) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrlrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrllll : EmptyBox (config 12 48) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) 20 4665) 3 18731) 20 1884) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrllllData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrlllrl : EmptyBox (config 12 48) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) 20 4665) 3 18731) 20 1884) 19 2806) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrlllrlData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrlllrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) 20 4665) 3 18731) 20 1884) 19 2806) 4 7921) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrlllrrlData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrlllrrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) 20 4665) 3 18731) 20 1884) 19 2806) 4 7921) 2 12715) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrlllrrrlData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrlllrrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) 20 4665) 3 18731) 20 1884) 19 2806) 4 7921) 2 12715) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrlllrrrrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) 20 4665) 3 18731) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrllrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) 20 4665) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrlrData
  decide +kernel

theorem case48lllrllrlrllrrlllrrrr : EmptyBox (config 12 48) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 2 11818) 5 12601) 29 42041) 19 6546) := by
  apply EmptyBox.test case48lllrllrlrllrrlllrrrrData
  decide +kernel

theorem case48lllrllrlrllrrllrllll : EmptyBox (config 12 48) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 25 10755) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllllData
  decide +kernel

theorem case48lllrllrlrllrrllrlllrllll : EmptyBox (config 12 48) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 25 10755) 25 16386) 5 12431) 29 40598) 4 7950) := by
  apply EmptyBox.test case48lllrllrlrllrrllrlllrllllData
  decide +kernel

theorem case48lllrllrlrllrrllrlllrlllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 25 10755) 25 16386) 5 12431) 29 40598) 4 7950) := by
  apply EmptyBox.test case48lllrllrlrllrrllrlllrlllrData
  decide +kernel

theorem case48lllrllrlrllrrllrlllrllr : EmptyBox (config 12 48) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 25 10755) 25 16386) 5 12431) 29 40598) := by
  apply EmptyBox.test case48lllrllrlrllrrllrlllrllrData
  decide +kernel

theorem case48lllrllrlrllrrllrlllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 25 10755) 25 16386) 5 12431) := by
  apply EmptyBox.test case48lllrllrlrllrrllrlllrlrData
  decide +kernel

theorem case48lllrllrlrllrrllrlllrr : EmptyBox (config 12 48) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 25 10755) 25 16386) := by
  apply EmptyBox.test case48lllrllrlrllrrllrlllrrData
  decide +kernel

theorem case48lllrllrlrllrrllrllrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 2 11769) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrllData
  decide +kernel

theorem case48lllrllrlrllrrllrllrlr : EmptyBox (config 12 48) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 2 11769) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrlrData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrlData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrlData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrlData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrrrl : EmptyBox (config 12 48) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) 25 10985) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrrlData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrrrrlll : EmptyBox (config 12 48) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) 25 10985) 25 16386) 29 42867) 2 11818) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrrrlllData
  decide +kernel

theorem case48lllrllrlrllrrllrllrrrrrrllrll : EmptyBox (config 12 48) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 12 48)) 4 19005) 20 20020) 29 48790) 2 9503) 4 11023) 5 19005) 5 11023) 20 10664) 4 6393) 3 24740) 2 13494) 29 28728) 29 37154) 5 14375) 20 6371) 3 20430) 29 45353) 19 7133) 4 9078) 5 12594) 20 2255) 19 2899) 4 10160) 25 10985) 25 16386) 29 42867) 2 11818) 28 92030) 2 12708) := by
  apply EmptyBox.test case48lllrllrlrllrrllrllrrrrrrllrllData
  decide +kernel
