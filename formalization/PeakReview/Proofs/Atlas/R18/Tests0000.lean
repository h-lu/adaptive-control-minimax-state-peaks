module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R18.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R18

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llllllllll : EmptyBox (config 18 0) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 4 7634) 20 9463) 5 11023) 2 21896) := by
  apply EmptyBox.test case00llllllllllData
  decide +kernel

theorem case00lllllllllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 4 7634) 20 9463) 5 11023) 2 21896) := by
  apply EmptyBox.test case00lllllllllrData
  decide +kernel

theorem case00llllllllrl : EmptyBox (config 18 0) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 4 7634) 20 9463) 5 11023) 20 4395) := by
  apply EmptyBox.test case00llllllllrlData
  decide +kernel

theorem case00llllllllrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 4 7634) 20 9463) 5 11023) 20 4395) := by
  apply EmptyBox.test case00llllllllrrData
  decide +kernel

theorem case00lllllllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 4 7634) 20 9463) := by
  apply EmptyBox.test case00lllllllrData
  decide +kernel

theorem case00llllllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 4 7634) := by
  apply EmptyBox.test case00llllllrData
  decide +kernel

theorem case00lllllrll : EmptyBox (config 18 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 28 70299) 5 11023) := by
  apply EmptyBox.test case00lllllrllData
  decide +kernel

theorem case00lllllrlrlll : EmptyBox (config 18 0) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 28 70299) 5 11023) 4 7634) 4 3430) 5 15421) := by
  apply EmptyBox.test case00lllllrlrlllData
  decide +kernel

theorem case00lllllrlrllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 28 70299) 5 11023) 4 7634) 4 3430) 5 15421) := by
  apply EmptyBox.test case00lllllrlrllrData
  decide +kernel

theorem case00lllllrlrlr : EmptyBox (config 18 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 28 70299) 5 11023) 4 7634) 4 3430) := by
  apply EmptyBox.test case00lllllrlrlrData
  decide +kernel

theorem case00lllllrlrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 28 70299) 5 11023) 4 7634) := by
  apply EmptyBox.test case00lllllrlrrData
  decide +kernel

theorem case00lllllrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) 2 25887) 28 70299) := by
  apply EmptyBox.test case00lllllrrData
  decide +kernel

theorem case00llllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 20 12652) := by
  apply EmptyBox.test case00llllrData
  decide +kernel

theorem case00lllrllll : EmptyBox (config 18 0) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 5 26988) := by
  apply EmptyBox.test case00lllrllllData
  decide +kernel

theorem case00lllrlllrll : EmptyBox (config 18 0) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 5 26988) 4 3206) 3 22402) := by
  apply EmptyBox.test case00lllrlllrllData
  decide +kernel

theorem case00lllrlllrlrll : EmptyBox (config 18 0) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 5 26988) 4 3206) 3 22402) 27 16386) 2 25015) := by
  apply EmptyBox.test case00lllrlllrlrllData
  decide +kernel

theorem case00lllrlllrlrlr : EmptyBox (config 18 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 5 26988) 4 3206) 3 22402) 27 16386) 2 25015) := by
  apply EmptyBox.test case00lllrlllrlrlrData
  decide +kernel

theorem case00lllrlllrlrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 5 26988) 4 3206) 3 22402) 27 16386) := by
  apply EmptyBox.test case00lllrlllrlrrData
  decide +kernel

theorem case00lllrlllrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 5 26988) 4 3206) := by
  apply EmptyBox.test case00lllrlllrrData
  decide +kernel

theorem case00lllrllrllll : EmptyBox (config 18 0) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) := by
  apply EmptyBox.test case00lllrllrllllData
  decide +kernel

theorem case00lllrllrlllrll : EmptyBox (config 18 0) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) := by
  apply EmptyBox.test case00lllrllrlllrllData
  decide +kernel

theorem case00lllrllrlllrlrll : EmptyBox (config 18 0) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) 5 23635) 2 27963) := by
  apply EmptyBox.test case00lllrllrlllrlrllData
  decide +kernel

theorem case00lllrllrlllrlrlr : EmptyBox (config 18 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) 5 23635) 2 27963) := by
  apply EmptyBox.test case00lllrllrlllrlrlrData
  decide +kernel

theorem case00lllrllrlllrlrrlll : EmptyBox (config 18 0) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) 5 23635) 2 27963) 20 10496) 3 26123) := by
  apply EmptyBox.test case00lllrllrlllrlrrlllData
  decide +kernel

theorem case00lllrllrlllrlrrllrl : EmptyBox (config 18 0) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) 5 23635) 2 27963) 20 10496) 3 26123) 4 1709) := by
  apply EmptyBox.test case00lllrllrlllrlrrllrlData
  decide +kernel

theorem case00lllrllrlllrlrrllrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) 5 23635) 2 27963) 20 10496) 3 26123) 4 1709) := by
  apply EmptyBox.test case00lllrllrlllrlrrllrrData
  decide +kernel

theorem case00lllrllrlllrlrrlr : EmptyBox (config 18 0) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) 5 23635) 2 27963) 20 10496) := by
  apply EmptyBox.test case00lllrllrlllrlrrlrData
  decide +kernel

theorem case00lllrllrlllrlrrr : EmptyBox (config 18 0) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) 2 24483) 5 23635) 2 27963) := by
  apply EmptyBox.test case00lllrllrlllrlrrrData
  decide +kernel

theorem case00lllrllrlllrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 20901) 27 16386) := by
  apply EmptyBox.test case00lllrllrlllrrData
  decide +kernel

theorem case00lllrllrllrl : EmptyBox (config 18 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) := by
  apply EmptyBox.test case00lllrllrllrlData
  decide +kernel

theorem case00lllrllrllrrl : EmptyBox (config 18 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) := by
  apply EmptyBox.test case00lllrllrllrrlData
  decide +kernel

theorem case00lllrllrllrrrlll : EmptyBox (config 18 0) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 20 5410) := by
  apply EmptyBox.test case00lllrllrllrrrlllData
  decide +kernel

theorem case00lllrllrllrrrllrll : EmptyBox (config 18 0) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 20 5410) 20 11069) 4 1859) := by
  apply EmptyBox.test case00lllrllrllrrrllrllData
  decide +kernel

theorem case00lllrllrllrrrllrlrlll : EmptyBox (config 18 0) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 20 5410) 20 11069) 4 1859) 19 11355) 28 46050) 5 30340) := by
  apply EmptyBox.test case00lllrllrllrrrllrlrlllData
  decide +kernel

theorem case00lllrllrllrrrllrlrllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 20 5410) 20 11069) 4 1859) 19 11355) 28 46050) 5 30340) := by
  apply EmptyBox.test case00lllrllrllrrrllrlrllrData
  decide +kernel

theorem case00lllrllrllrrrllrlrlr : EmptyBox (config 18 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 20 5410) 20 11069) 4 1859) 19 11355) 28 46050) := by
  apply EmptyBox.test case00lllrllrllrrrllrlrlrData
  decide +kernel

theorem case00lllrllrllrrrllrlrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 20 5410) 20 11069) 4 1859) 19 11355) := by
  apply EmptyBox.test case00lllrllrllrrrllrlrrData
  decide +kernel

theorem case00lllrllrllrrrllrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 20 5410) 20 11069) := by
  apply EmptyBox.test case00lllrllrllrrrllrrData
  decide +kernel

theorem case00lllrllrllrrrlrl : EmptyBox (config 18 0) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) := by
  apply EmptyBox.test case00lllrllrllrrrlrlData
  decide +kernel

theorem case00lllrllrllrrrlrrlllll : EmptyBox (config 18 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) 20 11540) 3 30737) 4 1709) 20 4480) := by
  apply EmptyBox.test case00lllrllrllrrrlrrlllllData
  decide +kernel

theorem case00lllrllrllrrrlrrllllrll : EmptyBox (config 18 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) 20 11540) 3 30737) 4 1709) 20 4480) 3 28262) 5 28932) := by
  apply EmptyBox.test case00lllrllrllrrrlrrllllrllData
  decide +kernel

theorem case00lllrllrllrrrlrrllllrlr : EmptyBox (config 18 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) 20 11540) 3 30737) 4 1709) 20 4480) 3 28262) 5 28932) := by
  apply EmptyBox.test case00lllrllrllrrrlrrllllrlrData
  decide +kernel

theorem case00lllrllrllrrrlrrllllrr : EmptyBox (config 18 0) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) 20 11540) 3 30737) 4 1709) 20 4480) 3 28262) := by
  apply EmptyBox.test case00lllrllrllrrrlrrllllrrData
  decide +kernel

theorem case00lllrllrllrrrlrrlllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) 20 11540) 3 30737) 4 1709) := by
  apply EmptyBox.test case00lllrllrllrrrlrrlllrData
  decide +kernel

theorem case00lllrllrllrrrlrrllr : EmptyBox (config 18 0) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) 20 11540) 3 30737) := by
  apply EmptyBox.test case00lllrllrllrrrlrrllrData
  decide +kernel

theorem case00lllrllrllrrrlrrlr : EmptyBox (config 18 0) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) 20 11540) := by
  apply EmptyBox.test case00lllrllrllrrrlrrlrData
  decide +kernel

theorem case00lllrllrllrrrlrrr : EmptyBox (config 18 0) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 3 26470) 2 22743) 5 30340) := by
  apply EmptyBox.test case00lllrllrllrrrlrrrData
  decide +kernel

theorem case00lllrllrllrrrrlllll : EmptyBox (config 18 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 0)) 20 24224) 4 18177) 29 48790) 5 19005) 4 7634) 20 16014) 29 28728) 29 37154) 4 4069) 5 26988) 3 21909) 2 21195) 2 26617) 28 47800) 2 29252) 3 27169) 5 30340) 4 2360) := by
  apply EmptyBox.test case00lllrllrllrrrrlllllData
  decide +kernel
