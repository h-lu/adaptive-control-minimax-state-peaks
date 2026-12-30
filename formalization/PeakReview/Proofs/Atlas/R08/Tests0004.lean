module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0004

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case04lllllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 5 11023) := by
  apply EmptyBox.test case04lllllllData
  decide +kernel

theorem case04llllllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 5 11023) 4 5836) := by
  apply EmptyBox.test case04llllllrlData
  decide +kernel

theorem case04llllllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 5 11023) 4 5836) := by
  apply EmptyBox.test case04llllllrrData
  decide +kernel

theorem case04lllllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) := by
  apply EmptyBox.test case04lllllrllData
  decide +kernel

theorem case04lllllrlrllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) 4 8621) := by
  apply EmptyBox.test case04lllllrlrllllData
  decide +kernel

theorem case04lllllrlrlllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) 4 8621) 2 23829) 5 23635) := by
  apply EmptyBox.test case04lllllrlrlllrllData
  decide +kernel

theorem case04lllllrlrlllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) 4 8621) 2 23829) 5 23635) := by
  apply EmptyBox.test case04lllllrlrlllrlrData
  decide +kernel

theorem case04lllllrlrlllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) 4 8621) 2 23829) := by
  apply EmptyBox.test case04lllllrlrlllrrData
  decide +kernel

theorem case04lllllrlrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) := by
  apply EmptyBox.test case04lllllrlrllrData
  decide +kernel

theorem case04lllllrlrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) := by
  apply EmptyBox.test case04lllllrlrlrData
  decide +kernel

theorem case04lllllrlrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) := by
  apply EmptyBox.test case04lllllrlrrData
  decide +kernel

theorem case04lllllrrllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) 2 21429) 3 21814) := by
  apply EmptyBox.test case04lllllrrllllData
  decide +kernel

theorem case04lllllrrlllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) 2 21429) 3 21814) 5 26988) := by
  apply EmptyBox.test case04lllllrrlllrlData
  decide +kernel

theorem case04lllllrrlllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) 2 21429) 3 21814) 5 26988) := by
  apply EmptyBox.test case04lllllrrlllrrData
  decide +kernel

theorem case04lllllrrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) 2 21429) := by
  apply EmptyBox.test case04lllllrrllrData
  decide +kernel

theorem case04lllllrrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) := by
  apply EmptyBox.test case04lllllrrlrData
  decide +kernel

theorem case04lllllrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) := by
  apply EmptyBox.test case04lllllrrrData
  decide +kernel

theorem case04llllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) := by
  apply EmptyBox.test case04llllrData
  decide +kernel

theorem case04lllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) := by
  apply EmptyBox.test case04lllrlData
  decide +kernel

theorem case04lllrrlllllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) := by
  apply EmptyBox.test case04lllrrlllllllData
  decide +kernel

theorem case04lllrrllllllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) 29 15511) := by
  apply EmptyBox.test case04lllrrllllllrlData
  decide +kernel

theorem case04lllrrllllllrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) 29 15511) 29 21665) := by
  apply EmptyBox.test case04lllrrllllllrrlData
  decide +kernel

theorem case04lllrrllllllrrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) 29 15511) 29 21665) 4 12688) := by
  apply EmptyBox.test case04lllrrllllllrrrlData
  decide +kernel

theorem case04lllrrllllllrrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) 29 15511) 29 21665) 4 12688) := by
  apply EmptyBox.test case04lllrrllllllrrrrData
  decide +kernel

theorem case04lllrrlllllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 3 26731) 5 22624) := by
  apply EmptyBox.test case04lllrrlllllrllData
  decide +kernel

theorem case04lllrrlllllrlrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 3 26731) 5 22624) 4 16538) := by
  apply EmptyBox.test case04lllrrlllllrlrlData
  decide +kernel

theorem case04lllrrlllllrlrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 3 26731) 5 22624) 4 16538) := by
  apply EmptyBox.test case04lllrrlllllrlrrData
  decide +kernel

theorem case04lllrrlllllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 3 26731) := by
  apply EmptyBox.test case04lllrrlllllrrData
  decide +kernel

theorem case04lllrrllllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) := by
  apply EmptyBox.test case04lllrrllllrData
  decide +kernel

theorem case04lllrrlllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) := by
  apply EmptyBox.test case04lllrrlllrlData
  decide +kernel

theorem case04lllrrlllrrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) 29 21091) := by
  apply EmptyBox.test case04lllrrlllrrlllData
  decide +kernel

theorem case04lllrrlllrrllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) 29 21091) 5 30340) 4 12646) := by
  apply EmptyBox.test case04lllrrlllrrllrllData
  decide +kernel

theorem case04lllrrlllrrllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) 29 21091) 5 30340) 4 12646) := by
  apply EmptyBox.test case04lllrrlllrrllrlrData
  decide +kernel

theorem case04lllrrlllrrllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) 29 21091) 5 30340) := by
  apply EmptyBox.test case04lllrrlllrrllrrData
  decide +kernel

theorem case04lllrrlllrrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) := by
  apply EmptyBox.test case04lllrrlllrrlrData
  decide +kernel

theorem case04lllrrlllrrrllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) := by
  apply EmptyBox.test case04lllrrlllrrrllllData
  decide +kernel

theorem case04lllrrlllrrrlllrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) 3 27017) 2 20755) 5 30112) := by
  apply EmptyBox.test case04lllrrlllrrrlllrlllData
  decide +kernel

theorem case04lllrrlllrrrlllrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) 3 27017) 2 20755) 5 30112) := by
  apply EmptyBox.test case04lllrrlllrrrlllrllrData
  decide +kernel

theorem case04lllrrlllrrrlllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) 3 27017) 2 20755) := by
  apply EmptyBox.test case04lllrrlllrrrlllrlrData
  decide +kernel

theorem case04lllrrlllrrrlllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) 3 27017) := by
  apply EmptyBox.test case04lllrrlllrrrlllrrData
  decide +kernel

theorem case04lllrrlllrrrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) := by
  apply EmptyBox.test case04lllrrlllrrrllrData
  decide +kernel

theorem case04lllrrlllrrrlrllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 3 19837) := by
  apply EmptyBox.test case04lllrrlllrrrlrllllData
  decide +kernel

theorem case04lllrrlllrrrlrlllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 3 19837) 20 6016) := by
  apply EmptyBox.test case04lllrrlllrrrlrlllrlData
  decide +kernel

theorem case04lllrrlllrrrlrlllrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 3 19837) 20 6016) 2 20348) 5 28875) := by
  apply EmptyBox.test case04lllrrlllrrrlrlllrrllData
  decide +kernel
