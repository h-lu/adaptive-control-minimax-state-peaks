module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0031

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case16llllrllrrlrlrlllrlllrlrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 7178) 4 16827) 2 10733) 19 8828) 29 39907) 5 14950) 29 43638) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrlllrlrrrData
  decide +kernel

theorem case16llllrllrrlrlrlllrlllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 7178) 4 16827) 2 10733) 19 8828) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrlllrrData
  decide +kernel

theorem case16llllrllrrlrlrlllrllrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 7178) 4 16827) 19 9398) 2 10643) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrllrllData
  decide +kernel

theorem case16llllrllrrlrlrlllrllrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 7178) 4 16827) 19 9398) 2 10643) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrllrlrData
  decide +kernel

theorem case16llllrllrrlrlrlllrllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 7178) 4 16827) 19 9398) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrllrrData
  decide +kernel

theorem case16llllrllrrlrlrlllrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 7178) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrlrData
  decide +kernel

theorem case16llllrllrrlrlrlllrrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 20 2529) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrllData
  decide +kernel

theorem case16llllrllrrlrlrlllrrlrlll : EmptyBox (config 20 16) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 20 2529) 19 7257) 4 16838) 25 17480) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrlrlllData
  decide +kernel

theorem case16llllrllrrlrlrlllrrlrllrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 20 2529) 19 7257) 4 16838) 25 17480) 25 22258) 29 38852) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrlrllrllData
  decide +kernel

theorem case16llllrllrrlrlrlllrrlrllrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 20 2529) 19 7257) 4 16838) 25 17480) 25 22258) 29 38852) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrlrllrlrData
  decide +kernel

theorem case16llllrllrrlrlrlllrrlrllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 20 2529) 19 7257) 4 16838) 25 17480) 25 22258) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrlrllrrData
  decide +kernel

theorem case16llllrllrrlrlrlllrrlrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 20 2529) 19 7257) 4 16838) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrlrlrData
  decide +kernel

theorem case16llllrllrrlrlrlllrrlrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 20 2529) 19 7257) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrlrrData
  decide +kernel

theorem case16llllrllrrlrlrlllrrrl : EmptyBox (config 20 16) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 2 10929) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrrlData
  decide +kernel

theorem case16llllrllrrlrlrlllrrrrl : EmptyBox (config 20 16) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 2 10929) 4 16827) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrrrlData
  decide +kernel

theorem case16llllrllrrlrlrlllrrrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) 29 28728) 5 16531) 20 4872) 2 10929) 4 16827) := by
  apply EmptyBox.test case16llllrllrrlrlrlllrrrrrData
  decide +kernel

theorem case16llllrllrrlrlrllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) 3 19552) := by
  apply EmptyBox.test case16llllrllrrlrlrllrData
  decide +kernel

theorem case16llllrllrrlrlrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) 19 13833) := by
  apply EmptyBox.test case16llllrllrrlrlrlrData
  decide +kernel

theorem case16llllrllrrlrlrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) 4 15249) 3 23928) := by
  apply EmptyBox.test case16llllrllrrlrlrrData
  decide +kernel

theorem case16llllrllrrlrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10894) := by
  apply EmptyBox.test case16llllrllrrlrrData
  decide +kernel

theorem case16llllrllrrrlllllllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) 5 10437) := by
  apply EmptyBox.test case16llllrllrrrlllllllllData
  decide +kernel

theorem case16llllrllrrrllllllllrllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) 5 10437) 19 7276) 3 19303) 20 3928) 29 28728) := by
  apply EmptyBox.test case16llllrllrrrllllllllrllllData
  decide +kernel

theorem case16llllrllrrrllllllllrlllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) 5 10437) 19 7276) 3 19303) 20 3928) 29 28728) 5 12261) := by
  apply EmptyBox.test case16llllrllrrrllllllllrlllrlData
  decide +kernel

theorem case16llllrllrrrllllllllrlllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) 5 10437) 19 7276) 3 19303) 20 3928) 29 28728) 5 12261) := by
  apply EmptyBox.test case16llllrllrrrllllllllrlllrrData
  decide +kernel

theorem case16llllrllrrrllllllllrllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) 5 10437) 19 7276) 3 19303) 20 3928) := by
  apply EmptyBox.test case16llllrllrrrllllllllrllrData
  decide +kernel

theorem case16llllrllrrrllllllllrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) 5 10437) 19 7276) 3 19303) := by
  apply EmptyBox.test case16llllrllrrrllllllllrlrData
  decide +kernel

theorem case16llllrllrrrllllllllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) 5 10437) 19 7276) := by
  apply EmptyBox.test case16llllrllrrrllllllllrrData
  decide +kernel

theorem case16llllrllrrrlllllllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) 11 20285) := by
  apply EmptyBox.test case16llllrllrrrlllllllrData
  decide +kernel

theorem case16llllrllrrrllllllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 2 14055) := by
  apply EmptyBox.test case16llllrllrrrllllllrData
  decide +kernel

theorem case16llllrllrrrlllllrllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 19 7297) 2 14055) 3 21170) 5 9385) := by
  apply EmptyBox.test case16llllrllrrrlllllrllllData
  decide +kernel

theorem case16llllrllrrrlllllrlllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 19 7297) 2 14055) 3 21170) 5 9385) 2 13077) := by
  apply EmptyBox.test case16llllrllrrrlllllrlllrlData
  decide +kernel

theorem case16llllrllrrrlllllrlllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 19 7297) 2 14055) 3 21170) 5 9385) 2 13077) := by
  apply EmptyBox.test case16llllrllrrrlllllrlllrrData
  decide +kernel

theorem case16llllrllrrrlllllrllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 19 7297) 2 14055) 3 21170) := by
  apply EmptyBox.test case16llllrllrrrlllllrllrData
  decide +kernel

theorem case16llllrllrrrlllllrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 19 7297) 2 14055) := by
  apply EmptyBox.test case16llllrllrrrlllllrlrData
  decide +kernel

theorem case16llllrllrrrlllllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) 4 12431) 19 7297) := by
  apply EmptyBox.test case16llllrllrrrlllllrrData
  decide +kernel

theorem case16llllrllrrrllllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) 20 5674) := by
  apply EmptyBox.test case16llllrllrrrllllrData
  decide +kernel

theorem case16llllrllrrrlllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) 4 14375) := by
  apply EmptyBox.test case16llllrllrrrlllrData
  decide +kernel

theorem case16llllrllrrrllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) 19 10335) := by
  apply EmptyBox.test case16llllrllrrrllrData
  decide +kernel

theorem case16llllrllrrrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 3 23334) := by
  apply EmptyBox.test case16llllrllrrrlrData
  decide +kernel

theorem case16llllrllrrrrllllllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 29 28728) := by
  apply EmptyBox.test case16llllrllrrrrllllllllData
  decide +kernel

theorem case16llllrllrrrrlllllllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 29 28728) 29 37928) := by
  apply EmptyBox.test case16llllrllrrrrlllllllrlData
  decide +kernel

theorem case16llllrllrrrrlllllllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 29 28728) 29 37928) := by
  apply EmptyBox.test case16llllrllrrrrlllllllrrData
  decide +kernel

theorem case16llllrllrrrrllllllrlll : EmptyBox (config 20 16) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) 19 7879) 29 28728) := by
  apply EmptyBox.test case16llllrllrrrrllllllrlllData
  decide +kernel

theorem case16llllrllrrrrllllllrllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) 19 7879) 29 28728) 2 13115) := by
  apply EmptyBox.test case16llllrllrrrrllllllrllrlData
  decide +kernel

theorem case16llllrllrrrrllllllrllrrl : EmptyBox (config 20 16) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) 19 7879) 29 28728) 2 13115) 29 40364) := by
  apply EmptyBox.test case16llllrllrrrrllllllrllrrlData
  decide +kernel

theorem case16llllrllrrrrllllllrllrrrl : EmptyBox (config 20 16) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) 19 7879) 29 28728) 2 13115) 29 40364) 5 14678) := by
  apply EmptyBox.test case16llllrllrrrrllllllrllrrrlData
  decide +kernel

theorem case16llllrllrrrrllllllrllrrrrl : EmptyBox (config 20 16) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) 19 7879) 29 28728) 2 13115) 29 40364) 5 14678) 29 43903) := by
  apply EmptyBox.test case16llllrllrrrrllllllrllrrrrlData
  decide +kernel

theorem case16llllrllrrrrllllllrllrrrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) 19 7879) 29 28728) 2 13115) 29 40364) 5 14678) 29 43903) := by
  apply EmptyBox.test case16llllrllrrrrllllllrllrrrrrData
  decide +kernel

theorem case16llllrllrrrrllllllrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) 19 7879) := by
  apply EmptyBox.test case16llllrllrrrrllllllrlrData
  decide +kernel

theorem case16llllrllrrrrllllllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) 4 12431) 3 19424) := by
  apply EmptyBox.test case16llllrllrrrrllllllrrData
  decide +kernel

theorem case16llllrllrrrrlllllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 6331) := by
  apply EmptyBox.test case16llllrllrrrrlllllrData
  decide +kernel

theorem case16llllrllrrrrllllrlll : EmptyBox (config 20 16) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 5805) 4 12431) 29 28728) := by
  apply EmptyBox.test case16llllrllrrrrllllrlllData
  decide +kernel

theorem case16llllrllrrrrllllrllrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 5805) 4 12431) 29 28728) 19 7471) 29 38622) := by
  apply EmptyBox.test case16llllrllrrrrllllrllrllData
  decide +kernel

theorem case16llllrllrrrrllllrllrlrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 5805) 4 12431) 29 28728) 19 7471) 29 38622) 5 14828) := by
  apply EmptyBox.test case16llllrllrrrrllllrllrlrlData
  decide +kernel

theorem case16llllrllrrrrllllrllrlrrl : EmptyBox (config 20 16) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 3 27805) 28 92820) 2 9260) 5 6094) 2 12368) 5 13582) 20 10474) 4 14375) 3 21625) 5 16191) 2 14146) 20 5805) 4 12431) 29 28728) 19 7471) 29 38622) 5 14828) 29 42893) := by
  apply EmptyBox.test case16llllrllrrrrllllrllrlrrlData
  decide +kernel
