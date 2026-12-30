module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0003

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case03lrlllllrrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) := by
  apply EmptyBox.test case03lrlllllrrlllData
  decide +kernel

theorem case03lrlllllrrllrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) 3 21788) 2 21896) := by
  apply EmptyBox.test case03lrlllllrrllrllData
  decide +kernel

theorem case03lrlllllrrllrlrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) 3 21788) 2 21896) 2 24040) := by
  apply EmptyBox.test case03lrlllllrrllrlrlData
  decide +kernel

theorem case03lrlllllrrllrlrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) 3 21788) 2 21896) 2 24040) := by
  apply EmptyBox.test case03lrlllllrrllrlrrData
  decide +kernel

theorem case03lrlllllrrllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) 3 21788) := by
  apply EmptyBox.test case03lrlllllrrllrrData
  decide +kernel

theorem case03lrlllllrrlrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) := by
  apply EmptyBox.test case03lrlllllrrlrlData
  decide +kernel

theorem case03lrlllllrrlrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) := by
  apply EmptyBox.test case03lrlllllrrlrrData
  decide +kernel

theorem case03lrlllllrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) := by
  apply EmptyBox.test case03lrlllllrrrData
  decide +kernel

theorem case03lrllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) := by
  apply EmptyBox.test case03lrllllrData
  decide +kernel

theorem case03lrlllrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 5 26234) 3 23265) := by
  apply EmptyBox.test case03lrlllrlllData
  decide +kernel

theorem case03lrlllrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 5 26234) 3 23265) := by
  apply EmptyBox.test case03lrlllrllrData
  decide +kernel

theorem case03lrlllrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 5 26234) := by
  apply EmptyBox.test case03lrlllrlrData
  decide +kernel

theorem case03lrlllrrllllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) 2 28777) 29 28728) := by
  apply EmptyBox.test case03lrlllrrllllllData
  decide +kernel

theorem case03lrlllrrlllllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) 2 28777) 29 28728) 4 14357) := by
  apply EmptyBox.test case03lrlllrrlllllrlData
  decide +kernel

theorem case03lrlllrrlllllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) 2 28777) 29 28728) 4 14357) := by
  apply EmptyBox.test case03lrlllrrlllllrrData
  decide +kernel

theorem case03lrlllrrllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) 2 28777) := by
  apply EmptyBox.test case03lrlllrrllllrData
  decide +kernel

theorem case03lrlllrrlllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) := by
  apply EmptyBox.test case03lrlllrrlllrData
  decide +kernel

theorem case03lrlllrrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) := by
  apply EmptyBox.test case03lrlllrrllrData
  decide +kernel

theorem case03lrlllrrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) := by
  apply EmptyBox.test case03lrlllrrlrData
  decide +kernel

theorem case03lrlllrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) := by
  apply EmptyBox.test case03lrlllrrrData
  decide +kernel

theorem case03lrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) := by
  apply EmptyBox.test case03lrllrData
  decide +kernel

theorem case03lrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) := by
  apply EmptyBox.test case03lrlrData
  decide +kernel

theorem case03lrrlllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) := by
  apply EmptyBox.test case03lrrlllllData
  decide +kernel

theorem case03lrrllllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) := by
  apply EmptyBox.test case03lrrllllrlData
  decide +kernel

theorem case03lrrllllrrllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 5 28445) := by
  apply EmptyBox.test case03lrrllllrrllllData
  decide +kernel

theorem case03lrrllllrrlllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 5 28445) := by
  apply EmptyBox.test case03lrrllllrrlllrData
  decide +kernel

theorem case03lrrllllrrllrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 5 28524) := by
  apply EmptyBox.test case03lrrllllrrllrllData
  decide +kernel

theorem case03lrrllllrrllrlrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 5 28524) 29 32513) := by
  apply EmptyBox.test case03lrrllllrrllrlrlData
  decide +kernel

theorem case03lrrllllrrllrlrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 5 28524) 29 32513) := by
  apply EmptyBox.test case03lrrllllrrllrlrrData
  decide +kernel

theorem case03lrrllllrrllrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 20 4435) := by
  apply EmptyBox.test case03lrrllllrrllrrlData
  decide +kernel

theorem case03lrrllllrrllrrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 20 4435) 5 29045) := by
  apply EmptyBox.test case03lrrllllrrllrrrlData
  decide +kernel

theorem case03lrrllllrrllrrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 20 4435) 5 29045) := by
  apply EmptyBox.test case03lrrllllrrllrrrrData
  decide +kernel

theorem case03lrrllllrrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) := by
  apply EmptyBox.test case03lrrllllrrlrData
  decide +kernel

theorem case03lrrllllrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) := by
  apply EmptyBox.test case03lrrllllrrrData
  decide +kernel

theorem case03lrrlllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) := by
  apply EmptyBox.test case03lrrlllrData
  decide +kernel

theorem case03lrrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) := by
  apply EmptyBox.test case03lrrllrData
  decide +kernel

theorem case03lrrlrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25459) 20 8783) 29 29959) := by
  apply EmptyBox.test case03lrrlrlllData
  decide +kernel

theorem case03lrrlrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25459) 20 8783) 29 29959) := by
  apply EmptyBox.test case03lrrlrllrData
  decide +kernel

theorem case03lrrlrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25459) 20 8783) := by
  apply EmptyBox.test case03lrrlrlrData
  decide +kernel

theorem case03lrrlrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25459) := by
  apply EmptyBox.test case03lrrlrrData
  decide +kernel

theorem case03lrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) := by
  apply EmptyBox.test case03lrrrData
  decide +kernel

theorem case03r : EmptyBox (config 8 3) (setLo (seed (config 8 3)) 20 20204) := by
  apply EmptyBox.test case03rData
  decide +kernel
