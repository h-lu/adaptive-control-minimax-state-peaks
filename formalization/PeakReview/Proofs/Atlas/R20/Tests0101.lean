module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0101

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case48lllrlrrrlllllllllllllllllrrlrlrrrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10619) 25 16386) 28 29541) 5 8894) 2 9464) 1 9503) 5 9285) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrlrlrrrrlData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrlrlrrrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10619) 25 16386) 28 29541) 5 8894) 2 9464) 1 9503) 5 9285) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrlrlrrrrrData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10619) 25 16386) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrlrrData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10649) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrrlData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrrrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10649) 25 16386) 28 30516) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrrrllData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrrrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10649) 25 16386) 28 30516) 1 9503) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrrrlrlData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrrrlrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10649) 25 16386) 28 30516) 1 9503) 5 8306) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrrrlrrlData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrrrlrrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10649) 25 16386) 28 30516) 1 9503) 5 8306) 2 9464) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrrrlrrrlData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrrrlrrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10649) 25 16386) 28 30516) 1 9503) 5 8306) 2 9464) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrrrlrrrrData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllllrrrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) 5 7608) 20 1452) 4 11614) 25 10649) 25 16386) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllllrrrrrData
  decide +kernel

theorem case48lllrlrrrllllllllllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) 2 10228) := by
  apply EmptyBox.test case48lllrlrrrllllllllllllllllrData
  decide +kernel

theorem case48lllrlrrrlllllllllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) 29 58772) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllllrData
  decide +kernel

theorem case48lllrlrrrllllllllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) 19 5378) := by
  apply EmptyBox.test case48lllrlrrrllllllllllllllrData
  decide +kernel

theorem case48lllrlrrrlllllllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) 4 12431) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllllrData
  decide +kernel

theorem case48lllrlrrrllllllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) 20 3603) := by
  apply EmptyBox.test case48lllrlrrrllllllllllllrData
  decide +kernel

theorem case48lllrlrrrlllllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 84605) := by
  apply EmptyBox.test case48lllrlrrrlllllllllllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllllllll : EmptyBox (config 20 48) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 29 55627) 19 3486) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllllllllData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 29 55627) 19 3486) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 29 55627) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllllllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) 1 9503) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) 1 9503) 19 2776) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrlrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrlrrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) 1 9503) 19 2776) 2 9582) 20 2009) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrlrrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrlrrlrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) 1 9503) 19 2776) 2 9582) 20 2009) 29 55078) 4 13735) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrlrrlrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrlrrlrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) 1 9503) 19 2776) 2 9582) 20 2009) 29 55078) 4 13735) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrlrrlrlrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrlrrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) 1 9503) 19 2776) 2 9582) 20 2009) 29 55078) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrlrrlrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrlrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) 1 9503) 19 2776) 2 9582) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrlrrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllllrrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) 4 12472) 4 13271) 25 10386) 25 16386) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllllrrrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) 19 6887) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 20 4119) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrlllll : EmptyBox (config 20 48) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrlllllData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) 1 9498) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrlrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrlrrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) 1 9498) 3 17895) 4 12151) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrlrrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrlrrlrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) 1 9498) 3 17895) 4 12151) 1 12390) 1 10757) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrlrrlrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrlrrlrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) 1 9498) 3 17895) 4 12151) 1 12390) 1 10757) 2 9837) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrlrrlrlrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrlrrlrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) 1 9498) 3 17895) 4 12151) 1 12390) 1 10757) 2 9837) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrlrrlrlrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrlrrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) 1 9498) 3 17895) 4 12151) 1 12390) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrlrrlrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrlrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) 20 2029) 1 9498) 3 17895) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrlrrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) 25 10561) 25 16387) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrlrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) 19 3249) 5 11686) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllllrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrlllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) 20 4072) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrlllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) 29 54201) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) 4 12967) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrlrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 5 11003) 19 7141) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlllrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlll : EmptyBox (config 20 48) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 5 11003) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlllData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 5 11003) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrllrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) 11 15611) 1 8591) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrrllData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) 11 15611) 1 8591) 19 2614) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrrlrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrrlrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) 11 15611) 1 8591) 19 2614) 2 11156) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrrlrrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrrlrrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) 11 15611) 1 8591) 19 2614) 2 11156) 20 1782) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrrlrrrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrrlrrrrl : EmptyBox (config 20 48) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) 11 15611) 1 8591) 19 2614) 2 11156) 20 1782) 1 11864) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrrlrrrrlData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrrlrrrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) 11 15611) 1 8591) 19 2614) 2 11156) 20 1782) 1 11864) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrrlrrrrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrlrrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) 5 11044) 28 29655) 4 13379) 11 15611) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrlrrrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) 4 12431) 19 6472) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrlrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) 2 10509) 20 4557) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrllrrData
  decide +kernel

theorem case48lllrlrrrllllllllllrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) 29 58696) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrlrData
  decide +kernel

theorem case48lllrlrrrllllllllllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) 5 9825) 28 85104) := by
  apply EmptyBox.test case48lllrlrrrllllllllllrrData
  decide +kernel

theorem case48lllrlrrrlllllllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 29 63564) := by
  apply EmptyBox.test case48lllrlrrrlllllllllrData
  decide +kernel

theorem case48lllrlrrrllllllllrllll : EmptyBox (config 20 48) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) := by
  apply EmptyBox.test case48lllrlrrrllllllllrllllData
  decide +kernel

theorem case48lllrlrrrllllllllrlllrlll : EmptyBox (config 20 48) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) 20 4336) 4 12431) 5 10494) := by
  apply EmptyBox.test case48lllrlrrrllllllllrlllrlllData
  decide +kernel

theorem case48lllrlrrrllllllllrlllrllrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) 20 4336) 4 12431) 5 10494) 19 5850) 2 12814) := by
  apply EmptyBox.test case48lllrlrrrllllllllrlllrllrllData
  decide +kernel

theorem case48lllrlrrrllllllllrlllrllrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) 20 4336) 4 12431) 5 10494) 19 5850) 2 12814) := by
  apply EmptyBox.test case48lllrlrrrllllllllrlllrllrlrData
  decide +kernel

theorem case48lllrlrrrllllllllrlllrllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) 20 4336) 4 12431) 5 10494) 19 5850) := by
  apply EmptyBox.test case48lllrlrrrllllllllrlllrllrrData
  decide +kernel

theorem case48lllrlrrrllllllllrlllrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) 20 4336) 4 12431) 5 10642) := by
  apply EmptyBox.test case48lllrlrrrllllllllrlllrlrlData
  decide +kernel

theorem case48lllrlrrrllllllllrlllrlrrlll : EmptyBox (config 20 48) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) 20 4336) 4 12431) 5 10642) 19 6056) 4 13247) 28 31373) := by
  apply EmptyBox.test case48lllrlrrrllllllllrlllrlrrlllData
  decide +kernel

theorem case48lllrlrrrllllllllrlllrlrrllrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 20 48)) 4 19005) 5 19005) 3 23265) 4 11023) 20 11834) 2 8910) 29 48790) 5 5952) 29 86202) 5 12629) 29 72035) 20 6606) 19 15151) 4 14375) 3 20899) 19 9877) 2 12049) 28 90717) 29 63138) 2 13870) 5 7898) 20 4336) 4 12431) 5 10642) 19 6056) 4 13247) 28 31373) 29 58305) 2 12814) := by
  apply EmptyBox.test case48lllrlrrrllllllllrlllrlrrllrllData
  decide +kernel
