module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0002

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case01lrlrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) := by
  apply EmptyBox.test case01lrlrlData
  decide +kernel

theorem case01lrlrrlllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) := by
  apply EmptyBox.test case01lrlrrlllllData
  decide +kernel

theorem case01lrlrrllllrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 20463) 2 18109) := by
  apply EmptyBox.test case01lrlrrllllrlllData
  decide +kernel

theorem case01lrlrrllllrllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 20463) 2 18109) 5 27261) := by
  apply EmptyBox.test case01lrlrrllllrllrlData
  decide +kernel

theorem case01lrlrrllllrllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 20463) 2 18109) 5 27261) := by
  apply EmptyBox.test case01lrlrrllllrllrrData
  decide +kernel

theorem case01lrlrrllllrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 20463) := by
  apply EmptyBox.test case01lrlrrllllrlrData
  decide +kernel

theorem case01lrlrrllllrrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 19668) 5 28192) := by
  apply EmptyBox.test case01lrlrrllllrrllData
  decide +kernel

theorem case01lrlrrllllrrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 19668) 5 28192) := by
  apply EmptyBox.test case01lrlrrllllrrlrData
  decide +kernel

theorem case01lrlrrllllrrr : EmptyBox (config 8 1) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 19668) := by
  apply EmptyBox.test case01lrlrrllllrrrData
  decide +kernel

theorem case01lrlrrlllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) := by
  apply EmptyBox.test case01lrlrrlllrData
  decide +kernel

theorem case01lrlrrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) := by
  apply EmptyBox.test case01lrlrrllrData
  decide +kernel

theorem case01lrlrrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) := by
  apply EmptyBox.test case01lrlrrlrData
  decide +kernel

theorem case01lrlrrrlllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 3 20088) 11 19160) 2 20642) := by
  apply EmptyBox.test case01lrlrrrlllllData
  decide +kernel

theorem case01lrlrrrllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 3 20088) 11 19160) 2 20642) := by
  apply EmptyBox.test case01lrlrrrllllrData
  decide +kernel

theorem case01lrlrrrlllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 3 20088) 11 19160) := by
  apply EmptyBox.test case01lrlrrrlllrData
  decide +kernel

theorem case01lrlrrrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 3 20088) := by
  apply EmptyBox.test case01lrlrrrllrData
  decide +kernel

theorem case01lrlrrrlrllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) 20 13555) 4 30118) 2 21183) := by
  apply EmptyBox.test case01lrlrrrlrllllData
  decide +kernel

theorem case01lrlrrrlrlllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) 20 13555) 4 30118) 2 21183) := by
  apply EmptyBox.test case01lrlrrrlrlllrData
  decide +kernel

theorem case01lrlrrrlrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) 20 13555) 4 30118) := by
  apply EmptyBox.test case01lrlrrrlrllrData
  decide +kernel

theorem case01lrlrrrlrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) 20 13555) := by
  apply EmptyBox.test case01lrlrrrlrlrData
  decide +kernel

theorem case01lrlrrrlrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) := by
  apply EmptyBox.test case01lrlrrrlrrData
  decide +kernel

theorem case01lrlrrrr : EmptyBox (config 8 1) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) := by
  apply EmptyBox.test case01lrlrrrrData
  decide +kernel

theorem case01lrr : EmptyBox (config 8 1) (setLo (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) := by
  apply EmptyBox.test case01lrrData
  decide +kernel

theorem case01r : EmptyBox (config 8 1) (setLo (seed (config 8 1)) 20 20328) := by
  apply EmptyBox.test case01rData
  decide +kernel

theorem case03lllllllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) 4 11023) 5 5789) := by
  apply EmptyBox.test case03lllllllllData
  decide +kernel

theorem case03llllllllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) 4 11023) 5 5789) 2 25887) := by
  apply EmptyBox.test case03llllllllrlData
  decide +kernel

theorem case03llllllllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) 4 11023) 5 5789) 2 25887) := by
  apply EmptyBox.test case03llllllllrrData
  decide +kernel

theorem case03lllllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) 4 11023) := by
  apply EmptyBox.test case03lllllllrData
  decide +kernel

theorem case03llllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) := by
  apply EmptyBox.test case03llllllrData
  decide +kernel

theorem case03lllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) := by
  apply EmptyBox.test case03lllllrData
  decide +kernel

theorem case03llllrlllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 29 66853) 2 20782) := by
  apply EmptyBox.test case03llllrlllllData
  decide +kernel

theorem case03llllrllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 29 66853) 2 20782) := by
  apply EmptyBox.test case03llllrllllrData
  decide +kernel

theorem case03llllrlllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 29 66853) := by
  apply EmptyBox.test case03llllrlllrData
  decide +kernel

theorem case03llllrllrllllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) 20 6319) 5 14767) := by
  apply EmptyBox.test case03llllrllrllllllData
  decide +kernel

theorem case03llllrllrlllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) 20 6319) 5 14767) := by
  apply EmptyBox.test case03llllrllrlllllrData
  decide +kernel

theorem case03llllrllrllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) 20 6319) := by
  apply EmptyBox.test case03llllrllrllllrData
  decide +kernel

theorem case03llllrllrlllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) 29 46928) := by
  apply EmptyBox.test case03llllrllrlllrlData
  decide +kernel

theorem case03llllrllrlllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) 29 46928) := by
  apply EmptyBox.test case03llllrllrlllrrData
  decide +kernel

theorem case03llllrllrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) := by
  apply EmptyBox.test case03llllrllrllrData
  decide +kernel

theorem case03llllrllrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) := by
  apply EmptyBox.test case03llllrllrlrData
  decide +kernel

theorem case03llllrllrrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 61136) 20 5277) := by
  apply EmptyBox.test case03llllrllrrllData
  decide +kernel

theorem case03llllrllrrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 61136) 20 5277) := by
  apply EmptyBox.test case03llllrllrrlrData
  decide +kernel

theorem case03llllrllrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 61136) := by
  apply EmptyBox.test case03llllrllrrrData
  decide +kernel

theorem case03llllrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) := by
  apply EmptyBox.test case03llllrlrData
  decide +kernel

theorem case03llllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) := by
  apply EmptyBox.test case03llllrrData
  decide +kernel

theorem case03lllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) := by
  apply EmptyBox.test case03lllrData
  decide +kernel

theorem case03llr : EmptyBox (config 8 3) (setLo (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) := by
  apply EmptyBox.test case03llrData
  decide +kernel

theorem case03lrlllllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) := by
  apply EmptyBox.test case03lrlllllllData
  decide +kernel

theorem case03lrllllllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) := by
  apply EmptyBox.test case03lrllllllrlData
  decide +kernel

theorem case03lrllllllrrllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) 29 28728) := by
  apply EmptyBox.test case03lrllllllrrllllData
  decide +kernel

theorem case03lrllllllrrlllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) 29 28728) 5 21487) := by
  apply EmptyBox.test case03lrllllllrrlllrlData
  decide +kernel

theorem case03lrllllllrrlllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) 29 28728) 5 21487) := by
  apply EmptyBox.test case03lrllllllrrlllrrData
  decide +kernel

theorem case03lrllllllrrllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) 4 14949) := by
  apply EmptyBox.test case03lrllllllrrllrlData
  decide +kernel

theorem case03lrllllllrrllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) 4 14949) := by
  apply EmptyBox.test case03lrllllllrrllrrData
  decide +kernel

theorem case03lrllllllrrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) := by
  apply EmptyBox.test case03lrllllllrrlrData
  decide +kernel

theorem case03lrllllllrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) := by
  apply EmptyBox.test case03lrllllllrrrData
  decide +kernel

theorem case03lrlllllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) := by
  apply EmptyBox.test case03lrlllllrlData
  decide +kernel
