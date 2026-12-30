module

public import PeakReview.Proofs.Press8.Part00266

/-! Terminal root 8. The kernel checks every transition on 167,921 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_20 : Block.ok 8 data27_20 :=
  Block.pass (b := (Block.add (Block.part data28_27 1272 2780) (Block.part data28_28 0 2880))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_27 1272 2780 (by decide +kernel)) (Block.ok.part holds28_28 0 2880 (by decide +kernel)))

theorem holds27_19 : Block.ok 8 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_25 3724 328) (Block.add data28_26 (Block.part data28_27 0 1272)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_25 3724 328 (by decide +kernel)) (Block.ok.add holds28_26 (Block.ok.part holds28_27 0 1272 (by decide +kernel))))

theorem holds27_18 : Block.ok 8 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_24 2065 1986) (Block.part data28_25 0 3724))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_24 2065 1986 (by decide +kernel)) (Block.ok.part holds28_25 0 3724 (by decide +kernel)))

theorem holds27_17 : Block.ok 8 data27_17 :=
  Block.pass (b := (Block.add (Block.part data28_23 546 3506) (Block.part data28_24 0 2065))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_23 546 3506 (by decide +kernel)) (Block.ok.part holds28_24 0 2065 (by decide +kernel)))

theorem holds27_16 : Block.ok 8 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_21 3012 1040) (Block.add data28_22 (Block.part data28_23 0 546)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_21 3012 1040 (by decide +kernel)) (Block.ok.add holds28_22 (Block.ok.part holds28_23 0 546 (by decide +kernel))))

theorem holds27_15 : Block.ok 8 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_20 1573 2478) (Block.part data28_21 0 3012))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_20 1573 2478 (by decide +kernel)) (Block.ok.part holds28_21 0 3012 (by decide +kernel)))

theorem holds27_14 : Block.ok 8 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_19 24 4028) (Block.part data28_20 0 1573))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_19 24 4028 (by decide +kernel)) (Block.ok.part holds28_20 0 1573 (by decide +kernel)))

theorem holds27_13 : Block.ok 8 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_17 2403 1649) (Block.add data28_18 (Block.part data28_19 0 24)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_17 2403 1649 (by decide +kernel)) (Block.ok.add holds28_18 (Block.ok.part holds28_19 0 24 (by decide +kernel))))

theorem holds27_12 : Block.ok 8 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_16 693 3358) (Block.part data28_17 0 2403))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 693 3358 (by decide +kernel)) (Block.ok.part holds28_17 0 2403 (by decide +kernel)))

theorem holds27_11 : Block.ok 8 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_14 3018 1034) (Block.add data28_15 (Block.part data28_16 0 693)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 3018 1034 (by decide +kernel)) (Block.ok.add holds28_15 (Block.ok.part holds28_16 0 693 (by decide +kernel))))

theorem holds27_10 : Block.ok 8 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_13 1392 2660) (Block.part data28_14 0 3018))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_13 1392 2660 (by decide +kernel)) (Block.ok.part holds28_14 0 3018 (by decide +kernel)))

theorem holds27_9 : Block.ok 8 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_11 3863 189) (Block.add data28_12 (Block.part data28_13 0 1392)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 3863 189 (by decide +kernel)) (Block.ok.add holds28_12 (Block.ok.part holds28_13 0 1392 (by decide +kernel))))

theorem holds27_8 : Block.ok 8 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_10 2288 1764) (Block.part data28_11 0 3863))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 2288 1764 (by decide +kernel)) (Block.ok.part holds28_11 0 3863 (by decide +kernel)))

theorem holds27_7 : Block.ok 8 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_9 832 3220) (Block.part data28_10 0 2288))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 832 3220 (by decide +kernel)) (Block.ok.part holds28_10 0 2288 (by decide +kernel)))

theorem holds27_6 : Block.ok 8 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_7 3464 588) (Block.add data28_8 (Block.part data28_9 0 832)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 3464 588 (by decide +kernel)) (Block.ok.add holds28_8 (Block.ok.part holds28_9 0 832 (by decide +kernel))))

theorem holds27_5 : Block.ok 8 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_6 2038 2014) (Block.part data28_7 0 3464))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 2038 2014 (by decide +kernel)) (Block.ok.part holds28_7 0 3464 (by decide +kernel)))

theorem holds27_4 : Block.ok 8 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_5 767 3285) (Block.part data28_6 0 2038))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 767 3285 (by decide +kernel)) (Block.ok.part holds28_6 0 2038 (by decide +kernel)))

theorem holds27_3 : Block.ok 8 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_3 3533 519) (Block.add data28_4 (Block.part data28_5 0 767)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 3533 519 (by decide +kernel)) (Block.ok.add holds28_4 (Block.ok.part holds28_5 0 767 (by decide +kernel))))

theorem holds27_2 : Block.ok 8 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 2361 1691) (Block.part data28_3 0 3533))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2361 1691 (by decide +kernel)) (Block.ok.part holds28_3 0 3533 (by decide +kernel)))

theorem holds27_1 : Block.ok 8 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 1216 2836) (Block.part data28_2 0 2361))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 1216 2836 (by decide +kernel)) (Block.ok.part holds28_2 0 2361 (by decide +kernel)))

theorem holds27_0 : Block.ok 8 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 1216))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 1216 (by decide +kernel)))

theorem holds26_18 : Block.ok 8 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_22 3524 524) data27_23)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 3524 524 (by decide +kernel)) holds27_23)

theorem holds26_17 : Block.ok 8 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_21 3006 1042) (Block.part data27_22 0 3524))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 3006 1042 (by decide +kernel)) (Block.ok.part holds27_22 0 3524 (by decide +kernel)))

theorem holds26_16 : Block.ok 8 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_20 2265 1783) (Block.part data27_21 0 3006))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 2265 1783 (by decide +kernel)) (Block.ok.part holds27_21 0 3006 (by decide +kernel)))

theorem holds26_15 : Block.ok 8 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_19 1517 2531) (Block.part data27_20 0 2265))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 1517 2531 (by decide +kernel)) (Block.ok.part holds27_20 0 2265 (by decide +kernel)))

theorem holds26_14 : Block.ok 8 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_18 691 3357) (Block.part data27_19 0 1517))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 691 3357 (by decide +kernel)) (Block.ok.part holds27_19 0 1517 (by decide +kernel)))

theorem holds26_13 : Block.ok 8 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_16 3862 186) (Block.add data27_17 (Block.part data27_18 0 691)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 3862 186 (by decide +kernel)) (Block.ok.add holds27_17 (Block.ok.part holds27_18 0 691 (by decide +kernel))))

theorem holds26_12 : Block.ok 8 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_15 2722 1326) (Block.part data27_16 0 3862))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 2722 1326 (by decide +kernel)) (Block.ok.part holds27_16 0 3862 (by decide +kernel)))

theorem holds26_11 : Block.ok 8 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_14 1707 2341) (Block.part data27_15 0 2722))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 1707 2341 (by decide +kernel)) (Block.ok.part holds27_15 0 2722 (by decide +kernel)))

theorem holds26_10 : Block.ok 8 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_13 615 3433) (Block.part data27_14 0 1707))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 615 3433 (by decide +kernel)) (Block.ok.part holds27_14 0 1707 (by decide +kernel)))

theorem holds26_9 : Block.ok 8 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_11 3360 688) (Block.add data27_12 (Block.part data27_13 0 615)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 3360 688 (by decide +kernel)) (Block.ok.add holds27_12 (Block.ok.part holds27_13 0 615 (by decide +kernel))))

theorem holds26_8 : Block.ok 8 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_10 2085 1963) (Block.part data27_11 0 3360))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 2085 1963 (by decide +kernel)) (Block.ok.part holds27_11 0 3360 (by decide +kernel)))

theorem holds26_7 : Block.ok 8 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_9 785 3263) (Block.part data27_10 0 2085))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 785 3263 (by decide +kernel)) (Block.ok.part holds27_10 0 2085 (by decide +kernel)))

theorem holds26_6 : Block.ok 8 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_7 3552 496) (Block.add data27_8 (Block.part data27_9 0 785)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 3552 496 (by decide +kernel)) (Block.ok.add holds27_8 (Block.ok.part holds27_9 0 785 (by decide +kernel))))

theorem holds26_5 : Block.ok 8 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_6 2188 1860) (Block.part data27_7 0 3552))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 2188 1860 (by decide +kernel)) (Block.ok.part holds27_7 0 3552 (by decide +kernel)))

theorem holds26_4 : Block.ok 8 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_5 893 3155) (Block.part data27_6 0 2188))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 893 3155 (by decide +kernel)) (Block.ok.part holds27_6 0 2188 (by decide +kernel)))

theorem holds26_3 : Block.ok 8 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 3657 391) (Block.add data27_4 (Block.part data27_5 0 893)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 3657 391 (by decide +kernel)) (Block.ok.add holds27_4 (Block.ok.part holds27_5 0 893 (by decide +kernel))))

theorem holds26_2 : Block.ok 8 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 2403 1645) (Block.part data27_3 0 3657))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 2403 1645 (by decide +kernel)) (Block.ok.part holds27_3 0 3657 (by decide +kernel)))

theorem holds26_1 : Block.ok 8 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 1240 2808) (Block.part data27_2 0 2403))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1240 2808 (by decide +kernel)) (Block.ok.part holds27_2 0 2403 (by decide +kernel)))

theorem holds26_0 : Block.ok 8 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 1240))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 1240 (by decide +kernel)))

theorem holds25_15 : Block.ok 8 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_17 3637 304) data26_18)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 3637 304 (by decide +kernel)) holds26_18)

theorem holds25_14 : Block.ok 8 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_16 3366 575) (Block.part data26_17 0 3637))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 3366 575 (by decide +kernel)) (Block.ok.part holds26_17 0 3637 (by decide +kernel)))
