module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R10.Data0002

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R10

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case02lllllllrlll : EmptyBox (config 10 2) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 5 11023) 29 76570) 29 40838) 2 25887) := by
  apply EmptyBox.test case02lllllllrlllData
  decide +kernel

theorem case02lllllllrllr : EmptyBox (config 10 2) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 5 11023) 29 76570) 29 40838) 2 25887) := by
  apply EmptyBox.test case02lllllllrllrData
  decide +kernel

theorem case02lllllllrlrl : EmptyBox (config 10 2) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 5 11023) 29 76570) 29 40838) 2 25571) := by
  apply EmptyBox.test case02lllllllrlrlData
  decide +kernel

theorem case02lllllllrlrr : EmptyBox (config 10 2) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 5 11023) 29 76570) 29 40838) 2 25571) := by
  apply EmptyBox.test case02lllllllrlrrData
  decide +kernel

theorem case02lllllllrr : EmptyBox (config 10 2) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 5 11023) 29 76570) := by
  apply EmptyBox.test case02lllllllrrData
  decide +kernel

theorem case02llllllrll : EmptyBox (config 10 2) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 29 63473) 5 11023) := by
  apply EmptyBox.test case02llllllrllData
  decide +kernel

theorem case02llllllrlr : EmptyBox (config 10 2) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 29 63473) 5 11023) := by
  apply EmptyBox.test case02llllllrlrData
  decide +kernel

theorem case02llllllrr : EmptyBox (config 10 2) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) 3 23265) 29 63473) := by
  apply EmptyBox.test case02llllllrrData
  decide +kernel

theorem case02lllllr : EmptyBox (config 10 2) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) 4 7157) := by
  apply EmptyBox.test case02lllllrData
  decide +kernel

theorem case02llllr : EmptyBox (config 10 2) (setLo (setHi (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 20 9635) := by
  apply EmptyBox.test case02llllrData
  decide +kernel

theorem case02lllrlllll : EmptyBox (config 10 2) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) 29 38544) 4 6830) 5 26988) 4 3580) := by
  apply EmptyBox.test case02lllrlllllData
  decide +kernel

theorem case02lllrllllr : EmptyBox (config 10 2) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) 29 38544) 4 6830) 5 26988) 4 3580) := by
  apply EmptyBox.test case02lllrllllrData
  decide +kernel

theorem case02lllrlllr : EmptyBox (config 10 2) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) 29 38544) 4 6830) 5 26988) := by
  apply EmptyBox.test case02lllrlllrData
  decide +kernel

theorem case02lllrllr : EmptyBox (config 10 2) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) 29 38544) 4 6830) := by
  apply EmptyBox.test case02lllrllrData
  decide +kernel

theorem case02lllrlrll : EmptyBox (config 10 2) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) 29 38544) 3 28449) 4 5619) := by
  apply EmptyBox.test case02lllrlrllData
  decide +kernel

theorem case02lllrlrlr : EmptyBox (config 10 2) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) 29 38544) 3 28449) 4 5619) := by
  apply EmptyBox.test case02lllrlrlrData
  decide +kernel

theorem case02lllrlrr : EmptyBox (config 10 2) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) 29 38544) 3 28449) := by
  apply EmptyBox.test case02lllrlrrData
  decide +kernel

theorem case02lllrr : EmptyBox (config 10 2) (setLo (setLo (setHi (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) 5 19005) 29 80701) := by
  apply EmptyBox.test case02lllrrData
  decide +kernel

theorem case02llr : EmptyBox (config 10 2) (setLo (setHi (setHi (seed (config 10 2)) 4 23246) 20 19876) 4 12790) := by
  apply EmptyBox.test case02llrData
  decide +kernel

theorem case02lr : EmptyBox (config 10 2) (setLo (setHi (seed (config 10 2)) 4 23246) 20 19876) := by
  apply EmptyBox.test case02lrData
  decide +kernel

theorem case02r : EmptyBox (config 10 2) (setLo (seed (config 10 2)) 4 23246) := by
  apply EmptyBox.test case02rData
  decide +kernel

theorem case10llllllllllll : EmptyBox (config 10 10) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) := by
  apply EmptyBox.test case10llllllllllllData
  decide +kernel

theorem case10lllllllllllrl : EmptyBox (config 10 10) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) := by
  apply EmptyBox.test case10lllllllllllrlData
  decide +kernel

theorem case10lllllllllllrrll : EmptyBox (config 10 10) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) := by
  apply EmptyBox.test case10lllllllllllrrllData
  decide +kernel

theorem case10lllllllllllrrlrll : EmptyBox (config 10 10) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) 29 72246) 5 3708) := by
  apply EmptyBox.test case10lllllllllllrrlrllData
  decide +kernel

theorem case10lllllllllllrrlrlr : EmptyBox (config 10 10) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) 29 72246) 5 3708) := by
  apply EmptyBox.test case10lllllllllllrrlrlrData
  decide +kernel

theorem case10lllllllllllrrlrr : EmptyBox (config 10 10) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) 29 72246) := by
  apply EmptyBox.test case10lllllllllllrrlrrData
  decide +kernel

theorem case10lllllllllllrrrl : EmptyBox (config 10 10) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) := by
  apply EmptyBox.test case10lllllllllllrrrlData
  decide +kernel

theorem case10lllllllllllrrrrll : EmptyBox (config 10 10) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) 29 72728) 3 12609) := by
  apply EmptyBox.test case10lllllllllllrrrrllData
  decide +kernel

theorem case10lllllllllllrrrrlrl : EmptyBox (config 10 10) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) 29 72728) 3 12609) 1 27256) := by
  apply EmptyBox.test case10lllllllllllrrrrlrlData
  decide +kernel

theorem case10lllllllllllrrrrlrr : EmptyBox (config 10 10) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) 29 72728) 3 12609) 1 27256) := by
  apply EmptyBox.test case10lllllllllllrrrrlrrData
  decide +kernel

theorem case10lllllllllllrrrrr : EmptyBox (config 10 10) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 3 9503) 4 4536) 1 23265) 29 47770) 29 72728) := by
  apply EmptyBox.test case10lllllllllllrrrrrData
  decide +kernel

theorem case10llllllllllrl : EmptyBox (config 10 10) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 29 47770) := by
  apply EmptyBox.test case10llllllllllrlData
  decide +kernel

theorem case10llllllllllrrl : EmptyBox (config 10 10) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 29 47770) 3 5979) := by
  apply EmptyBox.test case10llllllllllrrlData
  decide +kernel

theorem case10llllllllllrrrl : EmptyBox (config 10 10) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 29 47770) 3 5979) 4 4536) := by
  apply EmptyBox.test case10llllllllllrrrlData
  decide +kernel

theorem case10llllllllllrrrrll : EmptyBox (config 10 10) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 29 47770) 3 5979) 4 4536) 29 72344) 3 11213) := by
  apply EmptyBox.test case10llllllllllrrrrllData
  decide +kernel

theorem case10llllllllllrrrrlrl : EmptyBox (config 10 10) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 29 47770) 3 5979) 4 4536) 29 72344) 3 11213) 1 23265) := by
  apply EmptyBox.test case10llllllllllrrrrlrlData
  decide +kernel

theorem case10llllllllllrrrrlrr : EmptyBox (config 10 10) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 29 47770) 3 5979) 4 4536) 29 72344) 3 11213) 1 23265) := by
  apply EmptyBox.test case10llllllllllrrrrlrrData
  decide +kernel

theorem case10llllllllllrrrrr : EmptyBox (config 10 10) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) 2 23265) 29 47770) 3 5979) 4 4536) 29 72344) := by
  apply EmptyBox.test case10llllllllllrrrrrData
  decide +kernel

theorem case10lllllllllr : EmptyBox (config 10 10) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) 20 4809) := by
  apply EmptyBox.test case10lllllllllrData
  decide +kernel

theorem case10llllllllr : EmptyBox (config 10 10) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 81620) := by
  apply EmptyBox.test case10llllllllrData
  decide +kernel

theorem case10lllllllrll : EmptyBox (config 10 10) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 83380) 3 7393) := by
  apply EmptyBox.test case10lllllllrllData
  decide +kernel

theorem case10lllllllrlrl : EmptyBox (config 10 10) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 83380) 3 7393) 4 2335) := by
  apply EmptyBox.test case10lllllllrlrlData
  decide +kernel

theorem case10lllllllrlrrlll : EmptyBox (config 10 10) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 83380) 3 7393) 4 2335) 4 5516) 20 4401) 1 23265) := by
  apply EmptyBox.test case10lllllllrlrrlllData
  decide +kernel

theorem case10lllllllrlrrllr : EmptyBox (config 10 10) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 83380) 3 7393) 4 2335) 4 5516) 20 4401) 1 23265) := by
  apply EmptyBox.test case10lllllllrlrrllrData
  decide +kernel

theorem case10lllllllrlrrlr : EmptyBox (config 10 10) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 83380) 3 7393) 4 2335) 4 5516) 20 4401) := by
  apply EmptyBox.test case10lllllllrlrrlrData
  decide +kernel

theorem case10lllllllrlrrrlll : EmptyBox (config 10 10) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 83380) 3 7393) 4 2335) 4 5516) 20 5482) 2 25887) 29 34135) := by
  apply EmptyBox.test case10lllllllrlrrrlllData
  decide +kernel

theorem case10lllllllrlrrrllrl : EmptyBox (config 10 10) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 10)) 4 23246) 5 19005) 20 13074) 4 13483) 5 11023) 20 8282) 4 7820) 5 6393) 29 83380) 3 7393) 4 2335) 4 5516) 20 5482) 2 25887) 29 34135) 20 2322) := by
  apply EmptyBox.test case10lllllllrlrrrllrlData
  decide +kernel
