module

public import PeakReview.Proofs.Edge16S090.Part00076

/-! Terminal root 16. The kernel checks every transition on 167,602 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 3663 358) (Block.add data18_20 (Block.part data18_21 0 616)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3663 358 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 616 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 2615 1407) (Block.part data18_19 0 3663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2615 1407 (by decide +kernel)) (Block.ok.part holds18_19 0 3663 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 1591 2430) (Block.part data18_18 0 2615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1591 2430 (by decide +kernel)) (Block.ok.part holds18_18 0 2615 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 433 3588) (Block.part data18_17 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 433 3588 (by decide +kernel)) (Block.ok.part holds18_17 0 1591 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 3471 551) (Block.add data18_15 (Block.part data18_16 0 433)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3471 551 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 433 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 2521 1500) (Block.part data18_14 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2521 1500 (by decide +kernel)) (Block.ok.part holds18_14 0 3471 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1566 2455) (Block.part data18_13 0 2521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1566 2455 (by decide +kernel)) (Block.ok.part holds18_13 0 2521 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 558 3463) (Block.part data18_12 0 1566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 558 3463 (by decide +kernel)) (Block.ok.part holds18_12 0 1566 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3731 290) (Block.add data18_10 (Block.part data18_11 0 558)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3731 290 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 558 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2899 1122) (Block.part data18_9 0 3731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2899 1122 (by decide +kernel)) (Block.ok.part holds18_9 0 3731 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1961 2061) (Block.part data18_8 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1961 2061 (by decide +kernel)) (Block.ok.part holds18_8 0 2899 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 982 3039) (Block.part data18_7 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 982 3039 (by decide +kernel)) (Block.ok.part holds18_7 0 1961 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 237 3784) (Block.part data18_6 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 237 3784 (by decide +kernel)) (Block.ok.part holds18_6 0 982 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3366 656) (Block.add data18_4 (Block.part data18_5 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3366 656 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 237 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2419 1602) (Block.part data18_3 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2419 1602 (by decide +kernel)) (Block.ok.part holds18_3 0 3366 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1312 2709) (Block.part data18_2 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1312 2709 (by decide +kernel)) (Block.ok.part holds18_2 0 2419 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1312 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 2352 1601) data17_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2352 1601 (by decide +kernel)) holds17_31)

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_29 889 3063) (Block.part data17_30 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 889 3063 (by decide +kernel)) (Block.ok.part holds17_30 0 2352 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 3330 623) (Block.add data17_28 (Block.part data17_29 0 889)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3330 623 (by decide +kernel)) (Block.ok.add holds17_28 (Block.ok.part holds17_29 0 889 (by decide +kernel))))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 1853 2099) (Block.part data17_27 0 3330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1853 2099 (by decide +kernel)) (Block.ok.part holds17_27 0 3330 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 418 3535) (Block.part data17_26 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 418 3535 (by decide +kernel)) (Block.ok.part holds17_26 0 1853 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 2908 1045) (Block.add data17_24 (Block.part data17_25 0 418)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2908 1045 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 418 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 1478 2475) (Block.part data17_23 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1478 2475 (by decide +kernel)) (Block.ok.part holds17_23 0 2908 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 132 3820) (Block.part data17_22 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 132 3820 (by decide +kernel)) (Block.ok.part holds17_22 0 1478 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 2781 1172) (Block.add data17_20 (Block.part data17_21 0 132)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2781 1172 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 132 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 1426 2526) (Block.part data17_19 0 2781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1426 2526 (by decide +kernel)) (Block.ok.part holds17_19 0 2781 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 166 3787) (Block.part data17_18 0 1426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 166 3787 (by decide +kernel)) (Block.ok.part holds17_18 0 1426 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 2920 1033) (Block.add data17_16 (Block.part data17_17 0 166)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2920 1033 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 166 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 1730 2223) (Block.part data17_15 0 2920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1730 2223 (by decide +kernel)) (Block.ok.part holds17_15 0 2920 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 420 3532) (Block.part data17_14 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 420 3532 (by decide +kernel)) (Block.ok.part holds17_14 0 1730 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 3167 786) (Block.add data17_12 (Block.part data17_13 0 420)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3167 786 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 420 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1895 2057) (Block.part data17_11 0 3167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1895 2057 (by decide +kernel)) (Block.ok.part holds17_11 0 3167 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 593 3360) (Block.part data17_10 0 1895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 593 3360 (by decide +kernel)) (Block.ok.part holds17_10 0 1895 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3402 551) (Block.add data17_8 (Block.part data17_9 0 593)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3402 551 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 593 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2205 1748) (Block.part data17_7 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2205 1748 (by decide +kernel)) (Block.ok.part holds17_7 0 3402 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 972 2980) (Block.part data17_6 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 972 2980 (by decide +kernel)) (Block.ok.part holds17_6 0 2205 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3722 231) (Block.add data17_4 (Block.part data17_5 0 972)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3722 231 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 972 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2577 1375) (Block.part data17_3 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2577 1375 (by decide +kernel)) (Block.ok.part holds17_3 0 3722 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1377 2576) (Block.part data17_2 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1377 2576 (by decide +kernel)) (Block.ok.part holds17_2 0 2577 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1377 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 2643 1377) data16_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2643 1377 (by decide +kernel)) holds16_23)
