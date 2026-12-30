module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0074

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case31llllrlllrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) 5 7962) 20 6266) 4 9182) 20 2929) := by
  apply EmptyBox.test case31llllrlllrrData
  decide +kernel

theorem case31llllrllr : EmptyBox (config 8 31) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) 5 7962) 20 6266) := by
  apply EmptyBox.test case31llllrllrData
  decide +kernel

theorem case31llllrlrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) 5 7962) 29 33950) := by
  apply EmptyBox.test case31llllrlrlData
  decide +kernel

theorem case31llllrlrrll : EmptyBox (config 8 31) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) 5 7962) 29 33950) 29 63889) 4 11023) := by
  apply EmptyBox.test case31llllrlrrllData
  decide +kernel

theorem case31llllrlrrlrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) 5 7962) 29 33950) 29 63889) 4 11023) 5 11254) := by
  apply EmptyBox.test case31llllrlrrlrlData
  decide +kernel

theorem case31llllrlrrlrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) 5 7962) 29 33950) 29 63889) 4 11023) 5 11254) := by
  apply EmptyBox.test case31llllrlrrlrrData
  decide +kernel

theorem case31llllrlrrr : EmptyBox (config 8 31) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) 5 7962) 29 33950) 29 63889) := by
  apply EmptyBox.test case31llllrlrrrData
  decide +kernel

theorem case31llllrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) 3 7957) 20 8856) := by
  apply EmptyBox.test case31llllrrData
  decide +kernel

theorem case31lllr : EmptyBox (config 8 31) (setLo (setHi (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 15799) := by
  apply EmptyBox.test case31lllrData
  decide +kernel

theorem case31llrlllllll : EmptyBox (config 8 31) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 93160) 5 10807) 2 9503) := by
  apply EmptyBox.test case31llrlllllllData
  decide +kernel

theorem case31llrllllllrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 93160) 5 10807) 2 9503) 5 6268) := by
  apply EmptyBox.test case31llrllllllrlData
  decide +kernel

theorem case31llrllllllrrl : EmptyBox (config 8 31) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 93160) 5 10807) 2 9503) 5 6268) 4 21627) := by
  apply EmptyBox.test case31llrllllllrrlData
  decide +kernel

theorem case31llrllllllrrr : EmptyBox (config 8 31) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 93160) 5 10807) 2 9503) 5 6268) 4 21627) := by
  apply EmptyBox.test case31llrllllllrrrData
  decide +kernel

theorem case31llrlllllrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 93160) 5 10807) 3 9363) := by
  apply EmptyBox.test case31llrlllllrlData
  decide +kernel

theorem case31llrlllllrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 93160) 5 10807) 3 9363) := by
  apply EmptyBox.test case31llrlllllrrData
  decide +kernel

theorem case31llrllllr : EmptyBox (config 8 31) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 93160) := by
  apply EmptyBox.test case31llrllllrData
  decide +kernel

theorem case31llrlllrllll : EmptyBox (config 8 31) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 3 10560) 2 9503) := by
  apply EmptyBox.test case31llrlllrllllData
  decide +kernel

theorem case31llrlllrlllrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 3 10560) 2 9503) 5 6393) := by
  apply EmptyBox.test case31llrlllrlllrlData
  decide +kernel

theorem case31llrlllrlllrrl : EmptyBox (config 8 31) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 3 10560) 2 9503) 5 6393) 4 28744) := by
  apply EmptyBox.test case31llrlllrlllrrlData
  decide +kernel

theorem case31llrlllrlllrrr : EmptyBox (config 8 31) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 3 10560) 2 9503) 5 6393) 4 28744) := by
  apply EmptyBox.test case31llrlllrlllrrrData
  decide +kernel

theorem case31llrlllrllr : EmptyBox (config 8 31) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 3 10560) := by
  apply EmptyBox.test case31llrlllrllrData
  decide +kernel

theorem case31llrlllrlrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 2 8816) := by
  apply EmptyBox.test case31llrlllrlrlData
  decide +kernel

theorem case31llrlllrlrrl : EmptyBox (config 8 31) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 2 8816) 3 8243) := by
  apply EmptyBox.test case31llrlllrlrrlData
  decide +kernel

theorem case31llrlllrlrrrl : EmptyBox (config 8 31) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 2 8816) 3 8243) 4 28407) := by
  apply EmptyBox.test case31llrlllrlrrrlData
  decide +kernel

theorem case31llrlllrlrrrr : EmptyBox (config 8 31) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) 5 11023) 2 8816) 3 8243) 4 28407) := by
  apply EmptyBox.test case31llrlllrlrrrrData
  decide +kernel

theorem case31llrlllrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 4 25249) 28 80672) := by
  apply EmptyBox.test case31llrlllrrData
  decide +kernel

theorem case31llrllrllll : EmptyBox (config 8 31) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) := by
  apply EmptyBox.test case31llrllrllllData
  decide +kernel

theorem case31llrllrlllrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) := by
  apply EmptyBox.test case31llrllrlllrlData
  decide +kernel

theorem case31llrllrlllrrllll : EmptyBox (config 8 31) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 7878) 3 6881) := by
  apply EmptyBox.test case31llrllrlllrrllllData
  decide +kernel

theorem case31llrllrlllrrlllrlll : EmptyBox (config 8 31) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 7878) 3 6881) 3 12855) 3 9390) 2 12166) := by
  apply EmptyBox.test case31llrllrlllrrlllrlllData
  decide +kernel

theorem case31llrllrlllrrlllrllrl : EmptyBox (config 8 31) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 7878) 3 6881) 3 12855) 3 9390) 2 12166) 29 41971) := by
  apply EmptyBox.test case31llrllrlllrrlllrllrlData
  decide +kernel

theorem case31llrllrlllrrlllrllrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 7878) 3 6881) 3 12855) 3 9390) 2 12166) 29 41971) := by
  apply EmptyBox.test case31llrllrlllrrlllrllrrData
  decide +kernel

theorem case31llrllrlllrrlllrlr : EmptyBox (config 8 31) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 7878) 3 6881) 3 12855) 3 9390) := by
  apply EmptyBox.test case31llrllrlllrrlllrlrData
  decide +kernel

theorem case31llrllrlllrrlllrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 7878) 3 6881) 3 12855) := by
  apply EmptyBox.test case31llrllrlllrrlllrrData
  decide +kernel

theorem case31llrllrlllrrllr : EmptyBox (config 8 31) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 7878) := by
  apply EmptyBox.test case31llrllrlllrrllrData
  decide +kernel

theorem case31llrllrlllrrlrll : EmptyBox (config 8 31) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 8334) 3 6881) := by
  apply EmptyBox.test case31llrllrlllrrlrllData
  decide +kernel

theorem case31llrllrlllrrlrlr : EmptyBox (config 8 31) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 8334) 3 6881) := by
  apply EmptyBox.test case31llrllrlllrrlrlrData
  decide +kernel

theorem case31llrllrlllrrlrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) 4 22542) 20 8334) := by
  apply EmptyBox.test case31llrllrlllrrlrrData
  decide +kernel

theorem case31llrllrlllrrr : EmptyBox (config 8 31) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 5 5642) 2 6342) 28 88775) := by
  apply EmptyBox.test case31llrllrlllrrrData
  decide +kernel

theorem case31llrllrllrlll : EmptyBox (config 8 31) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 3 10985) 28 78086) 2 9503) := by
  apply EmptyBox.test case31llrllrllrlllData
  decide +kernel

theorem case31llrllrllrllr : EmptyBox (config 8 31) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 3 10985) 28 78086) 2 9503) := by
  apply EmptyBox.test case31llrllrllrllrData
  decide +kernel

theorem case31llrllrllrlr : EmptyBox (config 8 31) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 3 10985) 28 78086) := by
  apply EmptyBox.test case31llrllrllrlrData
  decide +kernel

theorem case31llrllrllrr : EmptyBox (config 8 31) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) 4 25888) 3 10985) := by
  apply EmptyBox.test case31llrllrllrrData
  decide +kernel

theorem case31llrllrlr : EmptyBox (config 8 31) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 29 53047) := by
  apply EmptyBox.test case31llrllrlrData
  decide +kernel

theorem case31llrllrrlll : EmptyBox (config 8 31) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 31)) 29 79419) 20 22798) 4 19005) 5 19005) 20 13938) 29 33950) 5 10414) 4 25924) 20 9329) 3 8715) := by
  apply EmptyBox.test case31llrllrrlllData
  decide +kernel
