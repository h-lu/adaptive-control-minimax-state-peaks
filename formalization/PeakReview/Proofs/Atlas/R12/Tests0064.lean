module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0064

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case25rllllllrllrlrrl : EmptyBox (config 12 25) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) 29 35615) 29 58147) 4 26516) 5 4626) 20 8733) 4 23007) 2 5551) 3 4366) := by
  apply EmptyBox.test case25rllllllrllrlrrlData
  decide +kernel

theorem case25rllllllrllrlrrrl : EmptyBox (config 12 25) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) 29 35615) 29 58147) 4 26516) 5 4626) 20 8733) 4 23007) 2 5551) 3 4366) 29 45078) := by
  apply EmptyBox.test case25rllllllrllrlrrrlData
  decide +kernel

theorem case25rllllllrllrlrrrr : EmptyBox (config 12 25) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) 29 35615) 29 58147) 4 26516) 5 4626) 20 8733) 4 23007) 2 5551) 3 4366) 29 45078) := by
  apply EmptyBox.test case25rllllllrllrlrrrrData
  decide +kernel

theorem case25rllllllrllrr : EmptyBox (config 12 25) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) 29 35615) 29 58147) 4 26516) 5 4626) 20 8733) := by
  apply EmptyBox.test case25rllllllrllrrData
  decide +kernel

theorem case25rllllllrlrl : EmptyBox (config 12 25) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) 29 35615) 29 58147) 4 26516) 29 45078) := by
  apply EmptyBox.test case25rllllllrlrlData
  decide +kernel

theorem case25rllllllrlrr : EmptyBox (config 12 25) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) 29 35615) 29 58147) 4 26516) 29 45078) := by
  apply EmptyBox.test case25rllllllrlrrData
  decide +kernel

theorem case25rllllllrr : EmptyBox (config 12 25) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) 29 35615) 29 58147) := by
  apply EmptyBox.test case25rllllllrrData
  decide +kernel

theorem case25rlllllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) 5 9937) := by
  apply EmptyBox.test case25rlllllrData
  decide +kernel

theorem case25rllllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 13472) := by
  apply EmptyBox.test case25rllllrData
  decide +kernel

theorem case25rlllrll : EmptyBox (config 12 25) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) := by
  apply EmptyBox.test case25rlllrllData
  decide +kernel

theorem case25rlllrlrl : EmptyBox (config 12 25) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) := by
  apply EmptyBox.test case25rlllrlrlData
  decide +kernel

theorem case25rlllrlrrlllllll : EmptyBox (config 12 25) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3275) := by
  apply EmptyBox.test case25rlllrlrrlllllllData
  decide +kernel

theorem case25rlllrlrrllllllrll : EmptyBox (config 12 25) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3275) 4 21433) 5 7527) := by
  apply EmptyBox.test case25rlllrlrrllllllrllData
  decide +kernel

theorem case25rlllrlrrllllllrlr : EmptyBox (config 12 25) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3275) 4 21433) 5 7527) := by
  apply EmptyBox.test case25rlllrlrrllllllrlrData
  decide +kernel

theorem case25rlllrlrrllllllrrl : EmptyBox (config 12 25) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3275) 4 21433) 5 7609) := by
  apply EmptyBox.test case25rlllrlrrllllllrrlData
  decide +kernel

theorem case25rlllrlrrllllllrrrll : EmptyBox (config 12 25) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3275) 4 21433) 5 7609) 28 80162) 4 22841) := by
  apply EmptyBox.test case25rlllrlrrllllllrrrllData
  decide +kernel

theorem case25rlllrlrrllllllrrrlr : EmptyBox (config 12 25) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3275) 4 21433) 5 7609) 28 80162) 4 22841) := by
  apply EmptyBox.test case25rlllrlrrllllllrrrlrData
  decide +kernel

theorem case25rlllrlrrllllllrrrr : EmptyBox (config 12 25) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3275) 4 21433) 5 7609) 28 80162) := by
  apply EmptyBox.test case25rlllrlrrllllllrrrrData
  decide +kernel

theorem case25rlllrlrrlllllrl : EmptyBox (config 12 25) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) := by
  apply EmptyBox.test case25rlllrlrrlllllrlData
  decide +kernel

theorem case25rlllrlrrlllllrrlll : EmptyBox (config 12 25) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 2 12664) := by
  apply EmptyBox.test case25rlllrlrrlllllrrlllData
  decide +kernel

theorem case25rlllrlrrlllllrrllrll : EmptyBox (config 12 25) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 2 12664) 3 9119) 5 7138) := by
  apply EmptyBox.test case25rlllrlrrlllllrrllrllData
  decide +kernel

theorem case25rlllrlrrlllllrrllrlrlll : EmptyBox (config 12 25) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 2 12664) 3 9119) 5 7138) 20 5806) 5 8654) 29 48136) := by
  apply EmptyBox.test case25rlllrlrrlllllrrllrlrlllData
  decide +kernel

theorem case25rlllrlrrlllllrrllrlrllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 2 12664) 3 9119) 5 7138) 20 5806) 5 8654) 29 48136) := by
  apply EmptyBox.test case25rlllrlrrlllllrrllrlrllrData
  decide +kernel

theorem case25rlllrlrrlllllrrllrlrlr : EmptyBox (config 12 25) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 2 12664) 3 9119) 5 7138) 20 5806) 5 8654) := by
  apply EmptyBox.test case25rlllrlrrlllllrrllrlrlrData
  decide +kernel

theorem case25rlllrlrrlllllrrllrlrr : EmptyBox (config 12 25) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 2 12664) 3 9119) 5 7138) 20 5806) := by
  apply EmptyBox.test case25rlllrlrrlllllrrllrlrrData
  decide +kernel

theorem case25rlllrlrrlllllrrllrr : EmptyBox (config 12 25) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 2 12664) 3 9119) := by
  apply EmptyBox.test case25rlllrlrrlllllrrllrrData
  decide +kernel

theorem case25rlllrlrrlllllrrlrll : EmptyBox (config 12 25) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 3 9119) 29 48469) := by
  apply EmptyBox.test case25rlllrlrrlllllrrlrllData
  decide +kernel

theorem case25rlllrlrrlllllrrlrlr : EmptyBox (config 12 25) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 3 9119) 29 48469) := by
  apply EmptyBox.test case25rlllrlrrlllllrrlrlrData
  decide +kernel

theorem case25rlllrlrrlllllrrlrr : EmptyBox (config 12 25) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) 4 21433) 3 9119) := by
  apply EmptyBox.test case25rlllrlrrlllllrrlrrData
  decide +kernel

theorem case25rlllrlrrlllllrrr : EmptyBox (config 12 25) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) 29 42998) 5 3603) 3 10271) := by
  apply EmptyBox.test case25rlllrlrrlllllrrrData
  decide +kernel

theorem case25rlllrlrrllllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) 20 8002) := by
  apply EmptyBox.test case25rlllrlrrllllrData
  decide +kernel

theorem case25rlllrlrrlllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) 4 24785) := by
  apply EmptyBox.test case25rlllrlrrlllrData
  decide +kernel

theorem case25rlllrlrrllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) 3 13550) := by
  apply EmptyBox.test case25rlllrlrrllrData
  decide +kernel

theorem case25rlllrlrrlr : EmptyBox (config 12 25) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 29 54352) := by
  apply EmptyBox.test case25rlllrlrrlrData
  decide +kernel

theorem case25rlllrlrrrlll : EmptyBox (config 12 25) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 4 25061) 20 8473) 5 14215) := by
  apply EmptyBox.test case25rlllrlrrrlllData
  decide +kernel

theorem case25rlllrlrrrllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 4 25061) 20 8473) 5 14215) := by
  apply EmptyBox.test case25rlllrlrrrllrData
  decide +kernel

theorem case25rlllrlrrrlr : EmptyBox (config 12 25) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 4 25061) 20 8473) := by
  apply EmptyBox.test case25rlllrlrrrlrData
  decide +kernel

theorem case25rlllrlrrrr : EmptyBox (config 12 25) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) 2 7526) 29 34776) 5 10747) 4 25061) := by
  apply EmptyBox.test case25rlllrlrrrrData
  decide +kernel

theorem case25rlllrr : EmptyBox (config 12 25) (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) 3 7528) 20 12121) := by
  apply EmptyBox.test case25rlllrrData
  decide +kernel

theorem case25rllr : EmptyBox (config 12 25) (setLo (setHi (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) 29 81386) := by
  apply EmptyBox.test case25rllrData
  decide +kernel

theorem case25rlr : EmptyBox (config 12 25) (setLo (setHi (setLo (seed (config 12 25)) 4 19005) 20 19107) 5 19005) := by
  apply EmptyBox.test case25rlrData
  decide +kernel

theorem case25rr : EmptyBox (config 12 25) (setLo (setLo (seed (config 12 25)) 4 19005) 20 19107) := by
  apply EmptyBox.test case25rrData
  decide +kernel

theorem case32lllllllllllll : EmptyBox (config 12 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) 11 22904) 20 4072) 29 36684) := by
  apply EmptyBox.test case32lllllllllllllData
  decide +kernel

theorem case32llllllllllllrll : EmptyBox (config 12 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) 11 22904) 20 4072) 29 36684) 29 63487) 5 6393) := by
  apply EmptyBox.test case32llllllllllllrllData
  decide +kernel

theorem case32llllllllllllrlrl : EmptyBox (config 12 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) 11 22904) 20 4072) 29 36684) 29 63487) 5 6393) 3 21896) := by
  apply EmptyBox.test case32llllllllllllrlrlData
  decide +kernel

theorem case32llllllllllllrlrr : EmptyBox (config 12 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) 11 22904) 20 4072) 29 36684) 29 63487) 5 6393) 3 21896) := by
  apply EmptyBox.test case32llllllllllllrlrrData
  decide +kernel

theorem case32llllllllllllrr : EmptyBox (config 12 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) 11 22904) 20 4072) 29 36684) 29 63487) := by
  apply EmptyBox.test case32llllllllllllrrData
  decide +kernel

theorem case32lllllllllllr : EmptyBox (config 12 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) 11 22904) 20 4072) := by
  apply EmptyBox.test case32lllllllllllrData
  decide +kernel

theorem case32llllllllllr : EmptyBox (config 12 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) 11 22904) := by
  apply EmptyBox.test case32llllllllllrData
  decide +kernel

theorem case32lllllllllr : EmptyBox (config 12 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) 4 6040) := by
  apply EmptyBox.test case32lllllllllrData
  decide +kernel

theorem case32llllllllr : EmptyBox (config 12 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 10 21952) := by
  apply EmptyBox.test case32llllllllrData
  decide +kernel

theorem case32lllllllrlllll : EmptyBox (config 12 32) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 32)) 4 19005) 5 19005) 20 12533) 4 11023) 29 80954) 3 25887) 20 8024) 5 11023) 2 25471) 4 5745) 29 56979) 28 87111) 29 28698) := by
  apply EmptyBox.test case32lllllllrlllllData
  decide +kernel
