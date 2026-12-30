module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0076

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case32lllllrrrr : EmptyBox (config 8 32) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 19005) 20 8479) 3 22494) 4 6242) := by
  apply EmptyBox.test case32lllllrrrrData
  decide +kernel

theorem case32llllrlll : EmptyBox (config 8 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 18772) 29 66302) 5 10888) := by
  apply EmptyBox.test case32llllrlllData
  decide +kernel

theorem case32llllrllrl : EmptyBox (config 8 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 18772) 29 66302) 5 10888) 4 6330) := by
  apply EmptyBox.test case32llllrllrlData
  decide +kernel

theorem case32llllrllrrll : EmptyBox (config 8 32) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 18772) 29 66302) 5 10888) 4 6330) 20 8664) 5 14410) := by
  apply EmptyBox.test case32llllrllrrllData
  decide +kernel

theorem case32llllrllrrlr : EmptyBox (config 8 32) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 18772) 29 66302) 5 10888) 4 6330) 20 8664) 5 14410) := by
  apply EmptyBox.test case32llllrllrrlrData
  decide +kernel

theorem case32llllrllrrr : EmptyBox (config 8 32) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 18772) 29 66302) 5 10888) 4 6330) 20 8664) := by
  apply EmptyBox.test case32llllrllrrrData
  decide +kernel

theorem case32llllrlr : EmptyBox (config 8 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 18772) 29 66302) := by
  apply EmptyBox.test case32llllrlrData
  decide +kernel

theorem case32llllrr : EmptyBox (config 8 32) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 29 34543) 5 18772) := by
  apply EmptyBox.test case32llllrrData
  decide +kernel

theorem case32lllrll : EmptyBox (config 8 32) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 5 7111) := by
  apply EmptyBox.test case32lllrllData
  decide +kernel

theorem case32lllrlrlll : EmptyBox (config 8 32) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 5 7111) 3 27442) 20 9570) 29 34543) := by
  apply EmptyBox.test case32lllrlrlllData
  decide +kernel

theorem case32lllrlrllr : EmptyBox (config 8 32) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 5 7111) 3 27442) 20 9570) 29 34543) := by
  apply EmptyBox.test case32lllrlrllrData
  decide +kernel

theorem case32lllrlrlr : EmptyBox (config 8 32) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 5 7111) 3 27442) 20 9570) := by
  apply EmptyBox.test case32lllrlrlrData
  decide +kernel

theorem case32lllrlrr : EmptyBox (config 8 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 5 7111) 3 27442) := by
  apply EmptyBox.test case32lllrlrrData
  decide +kernel

theorem case32lllrrll : EmptyBox (config 8 32) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) := by
  apply EmptyBox.test case32lllrrllData
  decide +kernel

theorem case32lllrrlrllll : EmptyBox (config 8 32) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) 4 14642) 29 23267) := by
  apply EmptyBox.test case32lllrrlrllllData
  decide +kernel

theorem case32lllrrlrlllrll : EmptyBox (config 8 32) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) 4 14642) 29 23267) 5 22931) 5 21088) := by
  apply EmptyBox.test case32lllrrlrlllrllData
  decide +kernel

theorem case32lllrrlrlllrlr : EmptyBox (config 8 32) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) 4 14642) 29 23267) 5 22931) 5 21088) := by
  apply EmptyBox.test case32lllrrlrlllrlrData
  decide +kernel

theorem case32lllrrlrlllrr : EmptyBox (config 8 32) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) 4 14642) 29 23267) 5 22931) := by
  apply EmptyBox.test case32lllrrlrlllrrData
  decide +kernel

theorem case32lllrrlrllrll : EmptyBox (config 8 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) 4 14642) 3 27326) 5 22783) := by
  apply EmptyBox.test case32lllrrlrllrllData
  decide +kernel

theorem case32lllrrlrllrlr : EmptyBox (config 8 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) 4 14642) 3 27326) 5 22783) := by
  apply EmptyBox.test case32lllrrlrllrlrData
  decide +kernel

theorem case32lllrrlrllrr : EmptyBox (config 8 32) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) 4 14642) 3 27326) := by
  apply EmptyBox.test case32lllrrlrllrrData
  decide +kernel

theorem case32lllrrlrlr : EmptyBox (config 8 32) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) 20 13286) := by
  apply EmptyBox.test case32lllrrlrlrData
  decide +kernel

theorem case32lllrrlrr : EmptyBox (config 8 32) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) 29 15102) 5 26923) := by
  apply EmptyBox.test case32lllrrlrrData
  decide +kernel

theorem case32lllrrr : EmptyBox (config 8 32) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) 4 11023) 5 19005) 29 34543) := by
  apply EmptyBox.test case32lllrrrData
  decide +kernel

theorem case32llr : EmptyBox (config 8 32) (setLo (setHi (setHi (seed (config 8 32)) 29 80832) 4 19005) 20 19482) := by
  apply EmptyBox.test case32llrData
  decide +kernel

theorem case32lr : EmptyBox (config 8 32) (setLo (setHi (seed (config 8 32)) 29 80832) 4 19005) := by
  apply EmptyBox.test case32lrData
  decide +kernel

theorem case32r : EmptyBox (config 8 32) (setLo (seed (config 8 32)) 29 80832) := by
  apply EmptyBox.test case32rData
  decide +kernel

theorem case33lllllll : EmptyBox (config 8 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) := by
  apply EmptyBox.test case33lllllllData
  decide +kernel

theorem case33llllllrllll : EmptyBox (config 8 33) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 20 5615) 5 12612) := by
  apply EmptyBox.test case33llllllrllllData
  decide +kernel

theorem case33llllllrlllr : EmptyBox (config 8 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 20 5615) 5 12612) := by
  apply EmptyBox.test case33llllllrlllrData
  decide +kernel

theorem case33llllllrllr : EmptyBox (config 8 33) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 20 5615) := by
  apply EmptyBox.test case33llllllrllrData
  decide +kernel

theorem case33llllllrlrll : EmptyBox (config 8 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) := by
  apply EmptyBox.test case33llllllrlrllData
  decide +kernel

theorem case33llllllrlrlrl : EmptyBox (config 8 33) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) 4 14334) := by
  apply EmptyBox.test case33llllllrlrlrlData
  decide +kernel

theorem case33llllllrlrlrrl : EmptyBox (config 8 33) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) 4 14334) 2 18964) := by
  apply EmptyBox.test case33llllllrlrlrrlData
  decide +kernel

theorem case33llllllrlrlrrr : EmptyBox (config 8 33) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) 4 14334) 2 18964) := by
  apply EmptyBox.test case33llllllrlrlrrrData
  decide +kernel

theorem case33llllllrlrrl : EmptyBox (config 8 33) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) := by
  apply EmptyBox.test case33llllllrlrrlData
  decide +kernel

theorem case33llllllrlrrrll : EmptyBox (config 8 33) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) 4 13352) 5 15297) := by
  apply EmptyBox.test case33llllllrlrrrllData
  decide +kernel

theorem case33llllllrlrrrlrlllll : EmptyBox (config 8 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) 4 13352) 5 15297) 20 6039) 3 19606) 29 45110) 28 54489) 2 22700) := by
  apply EmptyBox.test case33llllllrlrrrlrlllllData
  decide +kernel

theorem case33llllllrlrrrlrllllrl : EmptyBox (config 8 33) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) 4 13352) 5 15297) 20 6039) 3 19606) 29 45110) 28 54489) 2 22700) 1 9503) := by
  apply EmptyBox.test case33llllllrlrrrlrllllrlData
  decide +kernel

theorem case33llllllrlrrrlrllllrrl : EmptyBox (config 8 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 33)) 20 20631) 4 19005) 5 19005) 2 24053) 20 8344) 29 81378) 5 7982) 3 24056) 4 9259) 2 20832) 5 12612) 4 13352) 5 15297) 20 6039) 3 19606) 29 45110) 28 54489) 2 22700) 1 9503) 29 15630) := by
  apply EmptyBox.test case33llllllrlrrrlrllllrrlData
  decide +kernel
