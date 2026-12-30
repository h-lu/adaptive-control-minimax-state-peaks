module

public import PeakReview.Proofs.Atlas.R10.Part0011
public import PeakReview.Proofs.Atlas.R10.Tests0012
public import PeakReview.Proofs.Atlas.R10.Tests0013
public import PeakReview.Proofs.Atlas.R10.Tests0014

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R10

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case32lllllrlrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) :=
  EmptyBox.join 2 25887 case32lllllrlrrl case32lllllrlrrr

theorem case32lllllrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) :=
  EmptyBox.join 29 28728 case32lllllrlrl case32lllllrlrr

theorem case32lllllrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) :=
  EmptyBox.join 4 5379 case32lllllrll case32lllllrlr

theorem case32lllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) :=
  EmptyBox.join 20 14035 case32lllllrl case32lllllrr

theorem case32lllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) :=
  EmptyBox.join 5 19005 case32llllll case32lllllr

theorem case32llll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) :=
  EmptyBox.join 27 16386 case32lllll case32llllr

theorem case32lll : EmptyBox (config 10 32) (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) :=
  EmptyBox.join 4 9763 case32llll case32lllr

theorem case32llrlllllllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 73362) 4 5199) :=
  EmptyBox.join 5 6393 case32llrllllllllll case32llrlllllllllr

theorem case32llrllllllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 73362) :=
  EmptyBox.join 4 5199 case32llrlllllllll case32llrllllllllr

theorem case32llrlllllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) :=
  EmptyBox.join 29 73362 case32llrllllllll case32llrlllllllr

theorem case32llrllllllrlll : EmptyBox (config 10 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) 4 5304) 3 24059) :=
  EmptyBox.join 5 6393 case32llrllllllrllll case32llrllllllrlllr

theorem case32llrllllllrll : EmptyBox (config 10 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) 4 5304) :=
  EmptyBox.join 3 24059 case32llrllllllrlll case32llrllllllrllr

theorem case32llrllllllrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) :=
  EmptyBox.join 4 5304 case32llrllllllrll case32llrllllllrlr

theorem case32llrllllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) :=
  EmptyBox.join 29 75186 case32llrllllllrl case32llrllllllrr

theorem case32llrllllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) :=
  EmptyBox.join 2 25887 case32llrlllllll case32llrllllllr

theorem case32llrlllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) :=
  EmptyBox.join 20 6445 case32llrllllll case32llrlllllr

theorem case32llrllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) :=
  EmptyBox.join 5 11023 case32llrlllll case32llrllllr

theorem case32llrlll : EmptyBox (config 10 32) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) :=
  EmptyBox.join 3 27680 case32llrllll case32llrlllr

theorem case32llrll : EmptyBox (config 10 32) (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) :=
  EmptyBox.join 4 9763 case32llrlll case32llrllr

theorem case32llrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) :=
  EmptyBox.join 5 19005 case32llrll case32llrlr

theorem case32llr : EmptyBox (config 10 32) (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) :=
  EmptyBox.join 29 87065 case32llrl case32llrr

theorem case32ll : EmptyBox (config 10 32) (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) :=
  EmptyBox.join 29 48790 case32lll case32llr

theorem case32l : EmptyBox (config 10 32) (setHi (seed (config 10 32)) 4 23246) :=
  EmptyBox.join 20 19834 case32ll case32lr

theorem case32 : EmptyBox (config 10 32) (seed (config 10 32)) :=
  EmptyBox.join 4 23246 case32l case32r

theorem done32 : rejects (config 10 32) := EmptyBox.done case32

theorem case40llllllll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 2 25887) :=
  EmptyBox.join 28 58641 case40lllllllll case40llllllllr

theorem case40lllllll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) :=
  EmptyBox.join 2 25887 case40llllllll case40lllllllr

theorem case40llllllrr : EmptyBox (config 10 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 4 3365) :=
  EmptyBox.join 2 25177 case40llllllrrl case40llllllrrr

theorem case40llllllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) :=
  EmptyBox.join 4 3365 case40llllllrl case40llllllrr

theorem case40llllll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) :=
  EmptyBox.join 29 65520 case40lllllll case40llllllr

theorem case40lllllrlll : EmptyBox (config 10 40) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) 20 14060) 28 58641) :=
  EmptyBox.join 28 36592 case40lllllrllll case40lllllrlllr

theorem case40lllllrll : EmptyBox (config 10 40) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) 20 14060) :=
  EmptyBox.join 28 58641 case40lllllrlll case40lllllrllr

theorem case40lllllrl : EmptyBox (config 10 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) :=
  EmptyBox.join 20 14060 case40lllllrll case40lllllrlr

theorem case40lllllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) :=
  EmptyBox.join 1 9503 case40lllllrl case40lllllrr

theorem case40lllll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) :=
  EmptyBox.join 5 6393 case40llllll case40lllllr

theorem case40llllrrlllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) 20 14060) 5 6393) :=
  EmptyBox.join 29 61658 case40llllrrlllrl case40llllrrlllrr

theorem case40llllrrlll : EmptyBox (config 10 40) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) 20 14060) :=
  EmptyBox.join 5 6393 case40llllrrllll case40llllrrlllr

theorem case40llllrrll : EmptyBox (config 10 40) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) :=
  EmptyBox.join 20 14060 case40llllrrlll case40llllrrllr

theorem case40llllrrl : EmptyBox (config 10 40) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) :=
  EmptyBox.join 29 77362 case40llllrrll case40llllrrlr

theorem case40llllrr : EmptyBox (config 10 40) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) :=
  EmptyBox.join 2 25887 case40llllrrl case40llllrrr

theorem case40llllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) :=
  EmptyBox.join 29 50286 case40llllrl case40llllrr

theorem case40llll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) :=
  EmptyBox.join 4 5801 case40lllll case40llllr

theorem case40lll : EmptyBox (config 10 40) (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) :=
  EmptyBox.join 5 11023 case40llll case40lllr

theorem case40ll : EmptyBox (config 10 40) (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) :=
  EmptyBox.join 4 10001 case40lll case40llr

theorem case40l : EmptyBox (config 10 40) (setHi (seed (config 10 40)) 4 17243) :=
  EmptyBox.join 5 19005 case40ll case40lr

theorem case40 : EmptyBox (config 10 40) (seed (config 10 40)) :=
  EmptyBox.join 4 17243 case40l case40r

theorem done40 : rejects (config 10 40) := EmptyBox.done case40

theorem case42lllll : EmptyBox (config 10 42) (setHi (setHi (setHi (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) 5 9191) 29 65520) :=
  EmptyBox.join 4 4962 case42llllll case42lllllr

theorem case42llll : EmptyBox (config 10 42) (setHi (setHi (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) 5 9191) :=
  EmptyBox.join 29 65520 case42lllll case42llllr

theorem case42lll : EmptyBox (config 10 42) (setHi (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) :=
  EmptyBox.join 5 9191 case42llll case42lllr

theorem case42ll : EmptyBox (config 10 42) (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) :=
  EmptyBox.join 4 10005 case42lll case42llr

theorem case42l : EmptyBox (config 10 42) (setHi (seed (config 10 42)) 4 17250) :=
  EmptyBox.join 5 15846 case42ll case42lr

theorem case42 : EmptyBox (config 10 42) (seed (config 10 42)) :=
  EmptyBox.join 4 17250 case42l case42r

theorem done42 : rejects (config 10 42) := EmptyBox.done case42

theorem case48llrllll : EmptyBox (config 10 48) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 20 14060) 4 6393) :=
  EmptyBox.join 2 9503 case48llrlllll case48llrllllr

theorem case48llrlll : EmptyBox (config 10 48) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 20 14060) :=
  EmptyBox.join 4 6393 case48llrllll case48llrlllr

theorem case48llrll : EmptyBox (config 10 48) (setHi (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) :=
  EmptyBox.join 20 14060 case48llrlll case48llrllr

theorem case48llrl : EmptyBox (config 10 48) (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) :=
  EmptyBox.join 5 9697 case48llrll case48llrlr

theorem case48llr : EmptyBox (config 10 48) (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) :=
  EmptyBox.join 4 11023 case48llrl case48llrr

theorem case48ll : EmptyBox (config 10 48) (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) :=
  EmptyBox.join 29 48790 case48lll case48llr

theorem case48l : EmptyBox (config 10 48) (setHi (seed (config 10 48)) 4 19005) :=
  EmptyBox.join 5 17525 case48ll case48lr

theorem case48 : EmptyBox (config 10 48) (seed (config 10 48)) :=
  EmptyBox.join 4 19005 case48l case48r

theorem done48 : rejects (config 10 48) := EmptyBox.done case48

theorem case56lllllllllrll : EmptyBox (config 10 56) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) :=
  EmptyBox.join 2 12835 case56lllllllllrlll case56lllllllllrllr

theorem case56lllllllllrlrrrlr : EmptyBox (config 10 56) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) 29 72496) 5 3653) :=
  EmptyBox.join 4 9078 case56lllllllllrlrrrlrl case56lllllllllrlrrrlrr

theorem case56lllllllllrlrrrl : EmptyBox (config 10 56) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) 29 72496) :=
  EmptyBox.join 5 3653 case56lllllllllrlrrrll case56lllllllllrlrrrlr

theorem case56lllllllllrlrrr : EmptyBox (config 10 56) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) :=
  EmptyBox.join 29 72496 case56lllllllllrlrrrl case56lllllllllrlrrrr

theorem case56lllllllllrlrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) :=
  EmptyBox.join 3 8148 case56lllllllllrlrrl case56lllllllllrlrrr

theorem case56lllllllllrlr : EmptyBox (config 10 56) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) :=
  EmptyBox.join 29 49314 case56lllllllllrlrl case56lllllllllrlrr

theorem case56lllllllllrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) :=
  EmptyBox.join 4 6393 case56lllllllllrll case56lllllllllrlr

theorem case56lllllllllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) :=
  EmptyBox.join 20 4832 case56lllllllllrl case56lllllllllrr

theorem case56lllllllll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) :=
  EmptyBox.join 2 7933 case56llllllllll case56lllllllllr

theorem case56llllllll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) :=
  EmptyBox.join 5 6742 case56lllllllll case56llllllllr

theorem case56lllllll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) :=
  EmptyBox.join 20 6734 case56llllllll case56lllllllr

theorem case56llllll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) :=
  EmptyBox.join 29 84283 case56lllllll case56llllllr

theorem case56lllllrlllrrllrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) 29 48164) 29 72265) :=
  EmptyBox.join 3 11859 case56lllllrlllrrllrll case56lllllrlllrrllrlr

theorem case56lllllrlllrrllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) 29 48164) :=
  EmptyBox.join 29 72265 case56lllllrlllrrllrl case56lllllrlllrrllrr

theorem case56lllllrlllrrll : EmptyBox (config 10 56) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) :=
  EmptyBox.join 29 48164 case56lllllrlllrrlll case56lllllrlllrrllr

theorem case56lllllrlllrrl : EmptyBox (config 10 56) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) :=
  EmptyBox.join 20 5900 case56lllllrlllrrll case56lllllrlllrrlr

theorem case56lllllrlllrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) :=
  EmptyBox.join 4 15653 case56lllllrlllrrl case56lllllrlllrrr

theorem case56lllllrlllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) :=
  EmptyBox.join 2 8225 case56lllllrlllrl case56lllllrlllrr

theorem case56lllllrlll : EmptyBox (config 10 56) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) :=
  EmptyBox.join 3 8383 case56lllllrllll case56lllllrlllr

theorem case56lllllrllrrr : EmptyBox (config 10 56) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 20 2954) 29 26489) :=
  EmptyBox.join 2 7640 case56lllllrllrrrl case56lllllrllrrrr

theorem case56lllllrllrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 20 2954) :=
  EmptyBox.join 29 26489 case56lllllrllrrl case56lllllrllrrr

theorem case56lllllrllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) :=
  EmptyBox.join 20 2954 case56lllllrllrl case56lllllrllrr

theorem case56lllllrll : EmptyBox (config 10 56) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) :=
  EmptyBox.join 5 7107 case56lllllrlll case56lllllrllr

theorem case56lllllrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) :=
  EmptyBox.join 20 8875 case56lllllrll case56lllllrlr

theorem case56lllllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) :=
  EmptyBox.join 29 82300 case56lllllrl case56lllllrr

theorem case56lllll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) :=
  EmptyBox.join 4 11023 case56llllll case56lllllr

theorem case56llll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) :=
  EmptyBox.join 5 13483 case56lllll case56llllr

theorem case56lll : EmptyBox (config 10 56) (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) :=
  EmptyBox.join 20 11914 case56llll case56lllr

theorem case56llrllrll : EmptyBox (config 10 56) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) 20 11958) 4 26988) :=
  EmptyBox.join 5 7885 case56llrllrlll case56llrllrllr

theorem case56llrllrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) 20 11958) :=
  EmptyBox.join 4 26988 case56llrllrll case56llrllrlr

theorem case56llrllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) :=
  EmptyBox.join 20 11958 case56llrllrl case56llrllrr

theorem case56llrll : EmptyBox (config 10 56) (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) :=
  EmptyBox.join 3 8815 case56llrlll case56llrllr

theorem case56llrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) :=
  EmptyBox.join 29 79738 case56llrll case56llrlr

theorem case56llr : EmptyBox (config 10 56) (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) :=
  EmptyBox.join 5 13594 case56llrl case56llrr

theorem case56ll : EmptyBox (config 10 56) (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) :=
  EmptyBox.join 4 19005 case56lll case56llr

theorem case56l : EmptyBox (config 10 56) (setHi (seed (config 10 56)) 5 23246) :=
  EmptyBox.join 20 19678 case56ll case56lr

theorem case56 : EmptyBox (config 10 56) (seed (config 10 56)) :=
  EmptyBox.join 5 23246 case56l case56r

theorem done56 : rejects (config 10 56) := EmptyBox.done case56

theorem case58lllll : EmptyBox (config 10 58) (setHi (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) :=
  EmptyBox.join 5 6506 case58llllll case58lllllr

theorem case58llllrl : EmptyBox (config 10 58) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) 5 8985) :=
  EmptyBox.join 4 15467 case58llllrll case58llllrlr

theorem case58llllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) :=
  EmptyBox.join 5 8985 case58llllrl case58llllrr

theorem case58llll : EmptyBox (config 10 58) (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) :=
  EmptyBox.join 4 11023 case58lllll case58llllr

theorem case58lllrllrrr : EmptyBox (config 10 58) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) 29 37202) 3 8202) :=
  EmptyBox.join 5 3996 case58lllrllrrrl case58lllrllrrrr

theorem case58lllrllrr : EmptyBox (config 10 58) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) 29 37202) :=
  EmptyBox.join 3 8202 case58lllrllrrl case58lllrllrrr

theorem case58lllrllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) :=
  EmptyBox.join 29 37202 case58lllrllrl case58lllrllrr

theorem case58lllrll : EmptyBox (config 10 58) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) :=
  EmptyBox.join 4 6393 case58lllrlll case58lllrllr

theorem case58lllrlrllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) 20 6202) 3 7057) :=
  EmptyBox.join 20 3812 case58lllrlrllrl case58lllrlrllrr

theorem case58lllrlrll : EmptyBox (config 10 58) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) 20 6202) :=
  EmptyBox.join 3 7057 case58lllrlrlll case58lllrlrllr

theorem case58lllrlrl : EmptyBox (config 10 58) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) :=
  EmptyBox.join 20 6202 case58lllrlrll case58lllrlrlr

theorem case58lllrlr : EmptyBox (config 10 58) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) :=
  EmptyBox.join 20 14060 case58lllrlrl case58lllrlrr

theorem case58lllrl : EmptyBox (config 10 58) (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) :=
  EmptyBox.join 4 11023 case58lllrll case58lllrlr

theorem case58lllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) :=
  EmptyBox.join 5 7653 case58lllrl case58lllrr

theorem case58lll : EmptyBox (config 10 58) (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) :=
  EmptyBox.join 2 6881 case58llll case58lllr

theorem case58llr : EmptyBox (config 10 58) (setLo (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) :=
  EmptyBox.join 4 11023 case58llrl case58llrr

theorem case58ll : EmptyBox (config 10 58) (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) :=
  EmptyBox.join 29 63400 case58lll case58llr

theorem case58lrllll : EmptyBox (config 10 58) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) 4 26988) 20 14060) :=
  EmptyBox.join 5 5211 case58lrlllll case58lrllllr

theorem case58lrlll : EmptyBox (config 10 58) (setHi (setHi (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) 4 26988) :=
  EmptyBox.join 20 14060 case58lrllll case58lrlllr

theorem case58lrll : EmptyBox (config 10 58) (setHi (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) :=
  EmptyBox.join 4 26988 case58lrlll case58lrllr

theorem case58lrl : EmptyBox (config 10 58) (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) :=
  EmptyBox.join 5 8985 case58lrll case58lrlr

theorem case58lr : EmptyBox (config 10 58) (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) :=
  EmptyBox.join 29 62202 case58lrl case58lrr

theorem case58l : EmptyBox (config 10 58) (setHi (seed (config 10 58)) 5 15491) :=
  EmptyBox.join 4 19005 case58ll case58lr

theorem case58 : EmptyBox (config 10 58) (seed (config 10 58)) :=
  EmptyBox.join 5 15491 case58l case58r

theorem done58 : rejects (config 10 58) := EmptyBox.done case58

theorem checked (j : Fin 64) (h : allowed (config 10 j.val)) : rejects (config 10 j.val) := by
  fin_cases j
  · exact done00
  · contradiction
  · exact done02
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done10
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done16
  · contradiction
  · exact done18
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done26
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done40
  · contradiction
  · exact done42
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done56
  · contradiction
  · exact done58
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
