module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0005

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case04llllrrrrrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 28 59836) 5 30340) := by
  apply EmptyBox.test case04llllrrrrrrllData
  decide +kernel

theorem case04llllrrrrrrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 28 59836) 5 30340) 29 28078) := by
  apply EmptyBox.test case04llllrrrrrrlrlData
  decide +kernel

theorem case04llllrrrrrrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 28 59836) 5 30340) 29 28078) := by
  apply EmptyBox.test case04llllrrrrrrlrrData
  decide +kernel

theorem case04llllrrrrrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 28 59836) := by
  apply EmptyBox.test case04llllrrrrrrrData
  decide +kernel

theorem case04lllrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) := by
  apply EmptyBox.test case04lllrllData
  decide +kernel

theorem case04lllrlrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) 29 60148) 4 10767) := by
  apply EmptyBox.test case04lllrlrllData
  decide +kernel

theorem case04lllrlrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) 29 60148) 4 10767) 29 44208) := by
  apply EmptyBox.test case04lllrlrlrlData
  decide +kernel

theorem case04lllrlrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) 29 60148) 4 10767) 29 44208) := by
  apply EmptyBox.test case04lllrlrlrrData
  decide +kernel

theorem case04lllrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) 29 60148) := by
  apply EmptyBox.test case04lllrlrrData
  decide +kernel

theorem case04lllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) := by
  apply EmptyBox.test case04lllrrData
  decide +kernel

theorem case04llr : EmptyBox (config 16 4) (setLo (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) := by
  apply EmptyBox.test case04llrData
  decide +kernel

theorem case04lrl : EmptyBox (config 16 4) (setHi (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) := by
  apply EmptyBox.test case04lrlData
  decide +kernel

theorem case04lrrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) := by
  apply EmptyBox.test case04lrrllllData
  decide +kernel

theorem case04lrrlllrlllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 11546) 5 26754) := by
  apply EmptyBox.test case04lrrlllrlllllllData
  decide +kernel

theorem case04lrrlllrllllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 11546) 5 26754) := by
  apply EmptyBox.test case04lrrlllrllllllrData
  decide +kernel

theorem case04lrrlllrlllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 11546) := by
  apply EmptyBox.test case04lrrlllrlllllrData
  decide +kernel

theorem case04lrrlllrllllrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 19756) := by
  apply EmptyBox.test case04lrrlllrllllrlllData
  decide +kernel

theorem case04lrrlllrllllrllrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 19756) 2 19644) 4 19694) := by
  apply EmptyBox.test case04lrrlllrllllrllrllData
  decide +kernel

theorem case04lrrlllrllllrllrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 19756) 2 19644) 4 19694) := by
  apply EmptyBox.test case04lrrlllrllllrllrlrData
  decide +kernel

theorem case04lrrlllrllllrllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 19756) 2 19644) := by
  apply EmptyBox.test case04lrrlllrllllrllrrData
  decide +kernel

theorem case04lrrlllrllllrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 23081) := by
  apply EmptyBox.test case04lrrlllrllllrlrlData
  decide +kernel

theorem case04lrrlllrllllrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 23081) := by
  apply EmptyBox.test case04lrrlllrllllrlrrData
  decide +kernel

theorem case04lrrlllrllllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) := by
  apply EmptyBox.test case04lrrlllrllllrrData
  decide +kernel

theorem case04lrrlllrlllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) := by
  apply EmptyBox.test case04lrrlllrlllrData
  decide +kernel

theorem case04lrrlllrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) := by
  apply EmptyBox.test case04lrrlllrllrData
  decide +kernel

theorem case04lrrlllrlrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) := by
  apply EmptyBox.test case04lrrlllrlrllData
  decide +kernel

theorem case04lrrlllrlrlrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) := by
  apply EmptyBox.test case04lrrlllrlrlrllData
  decide +kernel

theorem case04lrrlllrlrlrlrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) 4 22819) 28 69729) 29 19376) := by
  apply EmptyBox.test case04lrrlllrlrlrlrlllData
  decide +kernel

theorem case04lrrlllrlrlrlrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) 4 22819) 28 69729) 29 19376) := by
  apply EmptyBox.test case04lrrlllrlrlrlrllrData
  decide +kernel

theorem case04lrrlllrlrlrlrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) 4 22819) 28 69729) := by
  apply EmptyBox.test case04lrrlllrlrlrlrlrData
  decide +kernel

theorem case04lrrlllrlrlrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) 4 22819) := by
  apply EmptyBox.test case04lrrlllrlrlrlrrData
  decide +kernel

theorem case04lrrlllrlrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) := by
  apply EmptyBox.test case04lrrlllrlrlrrData
  decide +kernel

theorem case04lrrlllrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) := by
  apply EmptyBox.test case04lrrlllrlrrData
  decide +kernel

theorem case04lrrlllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) := by
  apply EmptyBox.test case04lrrlllrrData
  decide +kernel

theorem case04lrrllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) := by
  apply EmptyBox.test case04lrrllrlData
  decide +kernel

theorem case04lrrllrrlllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) 4 28249) 28 65297) 4 26351) := by
  apply EmptyBox.test case04lrrllrrlllllllData
  decide +kernel

theorem case04lrrllrrllllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) 4 28249) 28 65297) 4 26351) := by
  apply EmptyBox.test case04lrrllrrllllllrData
  decide +kernel

theorem case04lrrllrrlllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) 4 28249) 28 65297) := by
  apply EmptyBox.test case04lrrllrrlllllrData
  decide +kernel

theorem case04lrrllrrllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) 4 28249) := by
  apply EmptyBox.test case04lrrllrrllllrData
  decide +kernel

theorem case04lrrllrrlllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) := by
  apply EmptyBox.test case04lrrllrrlllrData
  decide +kernel

theorem case04lrrllrrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) := by
  apply EmptyBox.test case04lrrllrrllrData
  decide +kernel

theorem case04lrrllrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) := by
  apply EmptyBox.test case04lrrllrrlrData
  decide +kernel

theorem case04lrrllrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) := by
  apply EmptyBox.test case04lrrllrrrData
  decide +kernel

theorem case04lrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) := by
  apply EmptyBox.test case04lrrlrData
  decide +kernel

theorem case04lrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) := by
  apply EmptyBox.test case04lrrrData
  decide +kernel

theorem case04r : EmptyBox (config 16 4) (setLo (seed (config 16 4)) 29 76362) := by
  apply EmptyBox.test case04rData
  decide +kernel

theorem case06lllllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 5 11023) := by
  apply EmptyBox.test case06lllllllData
  decide +kernel

theorem case06llllllrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 5 11023) 20 8018) 4 5753) := by
  apply EmptyBox.test case06llllllrllData
  decide +kernel

theorem case06llllllrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 5 11023) 20 8018) 4 5753) := by
  apply EmptyBox.test case06llllllrlrData
  decide +kernel

theorem case06llllllrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 5 11023) 20 8018) := by
  apply EmptyBox.test case06llllllrrData
  decide +kernel

theorem case06lllllrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 3 26829) 5 7111) := by
  apply EmptyBox.test case06lllllrllData
  decide +kernel

theorem case06lllllrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 3 26829) 5 7111) 4 13765) := by
  apply EmptyBox.test case06lllllrlrlData
  decide +kernel

theorem case06lllllrlrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 3 26829) 5 7111) 4 13765) := by
  apply EmptyBox.test case06lllllrlrrData
  decide +kernel

theorem case06lllllrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 3 26829) := by
  apply EmptyBox.test case06lllllrrData
  decide +kernel

theorem case06llllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) := by
  apply EmptyBox.test case06llllrData
  decide +kernel

theorem case06lllrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 29 21086) := by
  apply EmptyBox.test case06lllrlllData
  decide +kernel
