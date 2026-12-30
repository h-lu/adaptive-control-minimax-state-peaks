module

public import PeakReview.Proofs.Edge20S004.Part00062

/-! Terminal root 20. The kernel checks every transition on 163,109 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 1339 2524) (Block.part data9_9 0 2181))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1339 2524 (by decide +kernel)) (Block.ok.part holds9_9 0 2181 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 598 3264) (Block.part data9_8 0 1339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 598 3264 (by decide +kernel)) (Block.ok.part holds9_8 0 1339 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 3683 180) (Block.add data9_6 (Block.part data9_7 0 598)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3683 180 (by decide +kernel)) (Block.ok.add holds9_6 (Block.ok.part holds9_7 0 598 (by decide +kernel))))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2814 1048) (Block.part data9_5 0 3683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2814 1048 (by decide +kernel)) (Block.ok.part holds9_5 0 3683 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2103 1760) (Block.part data9_4 0 2814))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2103 1760 (by decide +kernel)) (Block.ok.part holds9_4 0 2814 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1500 2362) (Block.part data9_3 0 2103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1500 2362 (by decide +kernel)) (Block.ok.part holds9_3 0 2103 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 727 3136) (Block.part data9_2 0 1500))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 727 3136 (by decide +kernel)) (Block.ok.part holds9_2 0 1500 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 727))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 727 (by decide +kernel)))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_12 2289 1613) data8_13)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 2289 1613 (by decide +kernel)) holds8_13)

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_11 653 3249) (Block.part data8_12 0 2289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 653 3249 (by decide +kernel)) (Block.ok.part holds8_12 0 2289 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 3040 862) (Block.add data8_10 (Block.part data8_11 0 653)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3040 862 (by decide +kernel)) (Block.ok.add holds8_10 (Block.ok.part holds8_11 0 653 (by decide +kernel))))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_8 1430 2472) (Block.part data8_9 0 3040))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1430 2472 (by decide +kernel)) (Block.ok.part holds8_9 0 3040 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 3732 170) (Block.add data8_7 (Block.part data8_8 0 1430)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3732 170 (by decide +kernel)) (Block.ok.add holds8_7 (Block.ok.part holds8_8 0 1430 (by decide +kernel))))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 2100 1802) (Block.part data8_6 0 3732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2100 1802 (by decide +kernel)) (Block.ok.part holds8_6 0 3732 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 607 3295) (Block.part data8_5 0 2100))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 607 3295 (by decide +kernel)) (Block.ok.part holds8_5 0 2100 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2918 984) (Block.add data8_3 (Block.part data8_4 0 607)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2918 984 (by decide +kernel)) (Block.ok.add holds8_3 (Block.ok.part holds8_4 0 607 (by decide +kernel))))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1498 2404) (Block.part data8_2 0 2918))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1498 2404 (by decide +kernel)) (Block.ok.part holds8_2 0 2918 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1498 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_8 2218 1792) data7_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2218 1792 (by decide +kernel)) holds7_9)

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 444 3565) (Block.part data7_8 0 2218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 444 3565 (by decide +kernel)) (Block.ok.part holds7_8 0 2218 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_5 2694 1315) (Block.add data7_6 (Block.part data7_7 0 444)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2694 1315 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 444 (by decide +kernel))))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 968 3042) (Block.part data7_5 0 2694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 968 3042 (by decide +kernel)) (Block.ok.part holds7_5 0 2694 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 3297 712) (Block.add data7_3 (Block.part data7_4 0 968)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3297 712 (by decide +kernel)) (Block.ok.add holds7_3 (Block.ok.part holds7_4 0 968 (by decide +kernel))))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1643 2367) (Block.part data7_2 0 3297))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1643 2367 (by decide +kernel)) (Block.ok.part holds7_2 0 3297 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1643))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1643 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 2338 1522) data6_6)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2338 1522 (by decide +kernel)) holds6_6)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 790 3070) (Block.part data6_5 0 2338))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 790 3070 (by decide +kernel)) (Block.ok.part holds6_5 0 2338 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 3091 769) (Block.add data6_3 (Block.part data6_4 0 790)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3091 769 (by decide +kernel)) (Block.ok.add holds6_3 (Block.ok.part holds6_4 0 790 (by decide +kernel))))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1461 2399) (Block.part data6_2 0 3091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1461 2399 (by decide +kernel)) (Block.ok.part holds6_2 0 3091 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1461))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1461 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2964 660) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2964 660 (by decide +kernel)) holds5_4)

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2091 1532) (Block.part data5_3 0 2964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2091 1532 (by decide +kernel)) (Block.ok.part holds5_3 0 2964 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1096 2528) (Block.part data5_2 0 2091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1096 2528 (by decide +kernel)) (Block.ok.part holds5_2 0 2091 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1096))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1096 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2430 823) data4_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2430 823 (by decide +kernel)) holds4_3)

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1381 1872) (Block.part data4_2 0 2430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1381 1872 (by decide +kernel)) (Block.ok.part holds4_2 0 2430 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1381 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 118 3684)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 118 3684 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 178 3623) (Block.part data3_2 0 118))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 178 3623 (by decide +kernel)) (Block.ok.part holds3_2 0 118 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 178))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 178 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 1551 1714) data2_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1551 1714 (by decide +kernel)) holds2_2)

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 1551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 1551 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3593 137) data1_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3593 137 (by decide +kernel)) holds1_1)

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3593)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3593 (by decide +kernel))
